import OMAStatements.S_mo_322045

open OMA.S_mo_322045
open Set

namespace AffineBases

abbrev V := EuclideanSpace ℝ (Fin 8)
abbrev I := Fin 56

def bits (a : I) (i : Fin 8) : ℕ :=
  if ([23,27,29,30,39,43,45,46,53,54,57,58,71,75,77,78,83,86,89,92,99,101,106,108,113,114,116,120,135,139,141,142,147,149,154,156,163,166,169,172,177,178,180,184,197,198,201,202,209,210,212,216,225,226,228,232] : List ℕ).getD a.val 0 |>.testBit i.val then 1 else 0

def w (a : I) : V := WithLp.toLp 2 fun i => (bits a i : ℝ)

def spread (a b : I) : ℕ := ∑ i : Fin 8, if bits a i = bits b i then 0 else 1

def perm (k : Fin 3) (i : Fin 8) : Fin 8 :=
  (([[1,0,3,2,5,4,7,6],[0,2,4,6,1,3,5,7],[0,1,3,2,4,5,7,6]] : List (List (Fin 8))).getD k.val []).getD i.val 0

def back (k : Fin 3) (i : Fin 8) : Fin 8 :=
  (([[1,0,3,2,5,4,7,6],[0,4,1,5,2,6,3,7],[0,1,3,2,4,5,7,6]] : List (List (Fin 8))).getD k.val []).getD i.val 0

lemma perm_back : ∀ k i, back k (perm k i) = i := by decide
lemma back_perm : ∀ k i, perm k (back k i) = i := by decide

def p (k : Fin 3) : Fin 8 ≃ Fin 8 :=
  ⟨perm k, back k, perm_back k, back_perm k⟩

def step (k : Fin 3) (a : I) : I :=
  (([[5,4,7,6,1,0,3,2,11,10,9,8,29,28,31,30,36,38,37,39,32,34,33,35,41,40,43,42,13,12,15,14,20,22,21,23,16,18,17,19,25,24,27,26,47,46,45,44,53,52,55,54,49,48,51,50],[0,12,16,17,2,14,18,19,1,3,13,15,8,21,24,26,4,9,20,25,6,10,23,27,5,7,11,22,33,44,48,50,28,32,45,49,30,35,46,51,29,31,34,47,40,42,52,54,36,37,41,53,38,39,43,55],[1,0,2,3,5,4,6,7,10,11,8,9,29,28,30,31,32,34,33,35,36,38,37,39,40,41,43,42,13,12,14,15,16,18,17,19,20,22,21,23,24,25,27,26,46,47,44,45,48,49,51,50,52,53,55,54]] : List (List I)).getD k.val []).getD a.val 0

def unstep (k : Fin 3) (a : I) : I :=
  (([[5,4,7,6,1,0,3,2,11,10,9,8,29,28,31,30,36,38,37,39,32,34,33,35,41,40,43,42,13,12,15,14,20,22,21,23,16,18,17,19,25,24,27,26,47,46,45,44,53,52,55,54,49,48,51,50],[0,8,4,9,16,24,20,25,12,17,21,26,1,10,5,11,2,3,6,7,18,13,27,22,14,19,15,23,32,40,36,41,33,28,42,37,48,49,52,53,44,50,45,54,29,34,38,43,30,35,31,39,46,51,47,55],[1,0,2,3,5,4,6,7,10,11,8,9,29,28,30,31,32,34,33,35,36,38,37,39,40,41,43,42,13,12,14,15,16,18,17,19,20,22,21,23,24,25,27,26,46,47,44,45,48,49,51,50,52,53,55,54]] : List (List I)).getD k.val []).getD a.val 0

lemma step_surj (k : Fin 3) : Function.Surjective (step k) := by
  have h : ∀ k a, step k (unstep k a) = a := by decide
  exact fun a => ⟨unstep k a, h k a⟩

set_option maxHeartbeats 0 in
lemma step_bits : ∀ k a i, bits (step k a) i = bits a (back k i) := by decide

def run : List (Fin 3) → I → I
  | [], a => a
  | k :: ks, a => step k (run ks a)

def vw (a : I) : List (Fin 3) :=
  ([[],[2],[1,2,0],[1,2,0,1,1,2],[2,0],[0],[1,2,1,1,2,1,0],[0,1,2,0],[1,1,2],[2,0,1,1,2],[2,1,1,2],[0,1,1,2],[1,2],[1,2,1,1,2],[1,0],[2,0,1,0],[1,1,2,0],[1,1,2,0,1,1,2],[1,1,2,1,1,2,1,0],[1,0,1,2,0],[2,1,1,2,1,0],[1,1,2,1,1,2],[0,1,1,2,1,1,2,0],[2,1,0,1,2,1,0],[1,1,0],[2,0,1,1,0],[1,2,0,1,0],[1,2,1,0,1,2,1,0],[1,2,1,1,2,0],[0,1,2],[2,1,0],[0,1,0],[2,1,1,2,0],[1,1,2,1,1,2,0],[0,1,1,2,1,1,2],[2,1,0,1,2,0],[1,1,2,1,0],[1,1,2,1,0,1,2,0],[1,1,2,1,0,1,2],[1,0,1,2,1,0],[2,1,1,0],[0,1,1,0],[1,2,0,1,0,1,2],[0,1,2,0,1,0],[1,0,1,2],[2,0,1,0,1,2],[2,1,0,1,2],[0,1,0,1,2],[1,2,1,0],[1,2,1,0,1,2,0],[1,0,1,0],[2,1,0,1,0],[1,2,1,0,1,2],[0,1,2,1,0],[2,0,1,0,1,0],[0,1,0,1,0]] : List (List (Fin 3))).getD a.val []

def ew (a : I) : List (Fin 3) :=
  ([[],[],[2,1,2,1,2,1,1,2,1,2,1,2],[1,1,2,1,1,2,0,1,2,1],[2,1,2,1,2,1,1,2,1,2,1,2,1],[],[],[],[1,1],[1,2,1,1,2,0,1,2,1],[],[],[1],[],[],[],[2,1,2,1,1,2,1,2,1,2,1,2,0],[2,1,1,2,0,1,2,1],[],[],[],[],[],[],[],[],[],[],[1,2,1,1,2,0,1,2],[],[],[],[2,1,1,2,0,1,2],[1,1,2,1,1,2,0,1,2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List (Fin 3))).getD a.val []

lemma vertex_word : ∀ a, run (vw a) 0 = a := by decide

set_option maxHeartbeats 0 in
lemma edge_word : ∀ a, spread 0 a = 2 → run (ew a) 0 = 0 ∧ run (ew a) 1 = a := by
  decide

def alt (a : I) : I × I :=
  ([(0,0),(0,0),(0,0),(0,0),(0,0),(1,4),(2,4),(3,4),(0,0),(0,0),(1,8),(1,9),(0,0),(1,12),(2,12),(3,12),(0,0),(0,0),(2,16),(2,17),(4,16),(8,12),(3,20),(3,21),(8,16),(9,16),(8,17),(1,26),(0,0),(1,28),(2,28),(3,28),(0,0),(0,0),(3,32),(3,33),(4,32),(9,28),(2,36),(2,37),(8,32),(9,32),(9,33),(1,42),(12,33),(17,28),(1,44),(1,45),(16,33),(17,32),(17,33),(1,50),(4,48),(4,49),(4,50),(1,54)] : List (I × I)).getD a.val (0,0)

set_option maxHeartbeats 0 in
lemma alternate : ∀ a, a ≠ 0 → spread 0 a ≠ 2 →
    (alt a).1 ≠ 0 ∧ (alt a).1 ≠ a ∧
    ∀ i, bits 0 i + bits a i = bits (alt a).1 i + bits (alt a).2 i := by decide

lemma w_injective : Function.Injective w := by
  have h : ∀ a b : I, (∀ i, bits a i = bits b i) → a = b := by decide
  intro a b hab
  apply h a b
  intro i
  have h' := congrArg (fun x : V => x i) hab
  change (bits a i : ℝ) = (bits b i : ℝ) at h'
  exact_mod_cast h'

noncomputable def sym (k : Fin 3) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (p k)

lemma sym_w (k : Fin 3) (a : I) : sym k (w a) = w (step k a) := by
  ext i
  change (bits a (back k i) : ℝ) = (bits (step k a) i : ℝ)
  rw [step_bits]

noncomputable def motion : List (Fin 3) → V ≃ₗᵢ[ℝ] V
  | [] => LinearIsometryEquiv.refl ℝ V
  | k :: ks => (motion ks).trans (sym k)

lemma motion_w (ks : List (Fin 3)) (a : I) : motion ks (w a) = w (run ks a) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => change sym k (motion ks (w a)) = _; rw [ih, sym_w]; rfl

noncomputable def points : Finset V := by
  classical
  exact Finset.univ.image w

def P : Set V := convexHull ℝ (range w)

lemma coe_points : (points : Set V) = range w := by
  classical
  ext x
  simp [points]

lemma w_mem (a : I) : w a ∈ P := subset_convexHull ℝ _ ⟨a,rfl⟩

lemma motion_P (ks : List (Fin 3)) : motion ks '' P = P := by
  have hs : Function.Surjective (run ks) := by
    induction ks with
    | nil => exact fun x => ⟨x,rfl⟩
    | cons k ks ih => exact (step_surj k).comp ih
  change (motion ks).toLinearEquiv.toLinearMap '' convexHull ℝ (range w) = _
  rw [LinearMap.image_convexHull]
  congr 1
  rw [← range_comp]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨run ks a, (motion_w ks a).symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := hs a
    exact ⟨b, by change motion ks (w b) = w a; rw [motion_w,hb]⟩

lemma binary (a : I) (i : Fin 8) : w a i = 0 ∨ w a i = 1 := by
  change (bits a i : ℝ) = 0 ∨ (bits a i : ℝ) = 1
  unfold bits
  split <;> simp

lemma box {x : V} (hx : x ∈ P) (i : Fin 8) : 0 ≤ x i ∧ x i ≤ 1 := by
  apply convexHull_min (s := range w) (t := {x : V | 0 ≤ x i ∧ x i ≤ 1}) ?_ ?_ hx
  · rintro _ ⟨a,rfl⟩
    rcases binary a i with h | h <;> change 0 ≤ w a i ∧ w a i ≤ 1 <;> rw [h] <;> norm_num
  · intro x hx y hy a b ha hb hab
    change 0 ≤ x i ∧ x i ≤ 1 at hx
    change 0 ≤ y i ∧ y i ≤ 1 at hy
    change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    constructor <;> nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1,
      mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]

lemma boundary {x y a b c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hc : c = 0 ∨ c = 1)
    (h : a*x+b*y=c) : x = c := by
  rcases hc with rfl | rfl
  · by_contra hn
    have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hn)
    linarith [mul_pos ha hp, mul_nonneg hb.le hy.1]
  · by_contra hn
    have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne hx.2 hn)
    nlinarith [mul_pos ha hp, mul_nonneg hb.le (sub_nonneg.mpr hy.2)]

lemma corner_extreme {F : Set V} (hF : F ⊆ P) {a : I} (ha : w a ∈ F) :
    w a ∈ F.extremePoints ℝ := by
  refine ⟨ha, ?_⟩
  rintro x hx y hy ⟨r,s,hr,hs,hrs,h⟩
  ext i
  have he := congrArg (fun z : V => z i) h
  change r * x i + s * y i = w a i at he
  exact boundary (box (hF hx) i) (box (hF hy) i) hr hs hrs (binary a i) he

lemma hull_face {s F : Set V} (h : IsFace (convexHull ℝ s) F) :
    F = convexHull ℝ (s ∩ F) := by
  apply le_antisymm
  · intro x hx
    let C : Set V := {z ∈ convexHull ℝ s | z ∈ F → z ∈ convexHull ℝ (s ∩ F)}
    have hc : Convex ℝ C := by
      intro u hu v hv a b ha hb hab
      refine ⟨convex_convexHull ℝ s hu.1 hv.1 ha hb hab, ?_⟩
      intro hz
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have : b = 1 := by linarith
        simpa [this] using hv.2 (by simpa [this] using hz)
      rcases eq_or_lt_of_le hb with rfl | hb'
      · have : a = 1 := by linarith
        simpa [this] using hu.2 (by simpa [this] using hz)
      have hm : a • u + b • v ∈ openSegment ℝ u v := ⟨a,b,ha',hb',hab,rfl⟩
      exact convex_convexHull ℝ _ (hu.2 (h.2.left_mem_of_mem_openSegment hu.1 hv.1 hz hm))
        (hv.2 (h.2.right_mem_of_mem_openSegment hu.1 hv.1 hz hm)) ha hb hab
    have hsub : s ⊆ C := fun z hz => ⟨subset_convexHull ℝ s hz,
      fun hz' => subset_convexHull ℝ _ ⟨hz,hz'⟩⟩
    exact (convexHull_min hsub hc (h.2.subset hx)).2 hx
  · exact convexHull_min inter_subset_right h.1

lemma only_two {a b c : I} (hab : a ≠ b) {r : ℝ}
    (h : r • (w b - w a) = w c - w a) : c = a ∨ c = b := by
  have hd : ∃ i : Fin 8, w a i ≠ w b i := by
    by_contra! hh
    apply hab
    apply w_injective
    ext i
    exact hh i
  obtain ⟨i,hi⟩ := hd
  have he := congrArg (fun z : V => z i) h
  change r * (w b i - w a i) = w c i - w a i at he
  have hr : r = 0 ∨ r = 1 := by
    rcases binary a i with ha | ha <;> rcases binary b i with hb | hb <;>
      rcases binary c i with hc | hc <;> rw [ha,hb] at hi
    all_goals try contradiction
    all_goals
      rw [ha,hb,hc] at he
      norm_num at he
      first | (left; linarith) | (right; linarith)
  rcases hr with rfl | rfl
  · left
    apply w_injective
    exact sub_eq_zero.mp (by simpa using h.symm)
  · right
    apply w_injective
    have h' : w c - w a = w b - w a := by simpa using h.symm
    exact (sub_left_inj.mp h')

lemma edge_pair {E : Set V} (h : IsEdge P E) :
    ∃ a b : I, a ≠ b ∧ E = segment ℝ (w a) (w b) := by
  let S := range w ∩ E
  have hE : E = convexHull ℝ S := hull_face h.1
  have hr : Module.finrank ℝ (affineSpan ℝ S).direction = 1 := by
    have he := h.2
    rw [hE, affineSpan_convexHull] at he
    exact he
  have hd : ∃ a b : I, w a ∈ E ∧ w b ∈ E ∧ a ≠ b := by
    by_contra! hn
    have hsmall : S.Subsingleton := by
      rintro x ⟨⟨a,rfl⟩,ha⟩ y ⟨⟨b,rfl⟩,hb⟩
      rw [hn a b ha hb]
    have hz : (affineSpan ℝ S).direction = ⊥ := by
      rw [direction_affineSpan]
      apply le_antisymm _ bot_le
      rw [vectorSpan_def, Submodule.span_le]
      rintro x ⟨u,hu,v,hv,rfl⟩
      simp [hsmall hu hv]
    rw [hz] at hr
    simp at hr
  obtain ⟨a,b,ha,hb,hab⟩ := hd
  have hsub : ({w a,w b} : Set V) ⊆ S := by
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨⟨a,rfl⟩,ha⟩
    · obtain rfl : x = w b := hx
      exact ⟨⟨b,rfl⟩,hb⟩
  have hdir : (affineSpan ℝ ({w a,w b} : Set V)).direction =
      (affineSpan ℝ S).direction := by
    apply Submodule.eq_of_le_of_finrank_le
      (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
    rw [hr, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub,
      finrank_span_singleton (sub_ne_zero.mpr (Ne.symm (w_injective.ne hab)))]
  have heq : S = ({w a,w b} : Set V) := by
    apply le_antisymm _ hsub
    rintro x hx
    obtain ⟨c,rfl⟩ := hx.1
    have hm := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx)
      (mem_affineSpan ℝ (hsub (show w a ∈ ({w a,w b} : Set V) by simp)))
    rw [← hdir, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub,
      vsub_eq_sub, Submodule.mem_span_singleton] at hm
    obtain ⟨r,hr'⟩ := hm
    rcases only_two hab hr' with rfl | rfl <;> simp
  exact ⟨a,b,hab,by rw [hE,heq,convexHull_pair]⟩

lemma run_surj (ks : List (Fin 3)) : Function.Surjective (run ks) := by
  induction ks with
  | nil => exact fun x => ⟨x,rfl⟩
  | cons k ks ih => exact (step_surj k).comp ih

lemma motion_segment (ks : List (Fin 3)) (a b : I) :
    motion ks '' segment ℝ (w a) (w b) =
      segment ℝ (w (run ks a)) (w (run ks b)) := by
  change (motion ks).toLinearEquiv.toLinearMap.toAffineMap '' _ = _
  rw [image_segment]
  change segment ℝ (motion ks (w a)) (motion ks (w b)) = _
  rw [motion_w,motion_w]

lemma move_edge {E : Set V} (h : IsEdge P E) :
    ∃ g : V ≃ᵢ V, g '' P = P ∧ g '' segment ℝ (w 0) (w 1) = E := by
  obtain ⟨a,b,hab,hE⟩ := edge_pair h
  obtain ⟨j,hj⟩ := run_surj (vw a) b
  have hj0 : j ≠ 0 := by
    intro he
    subst j
    exact hab ((vertex_word a).symm.trans hj)
  have he : motion (vw a) '' segment ℝ (w 0) (w j) = E := by
    rw [motion_segment,vertex_word,hj,hE]
  have hspread : spread 0 j = 2 := by
    by_contra hd
    obtain ⟨hc₀,hcj,hs⟩ := alternate j hj0 hd
    have hsum : w 0 + w j = w (alt j).1 + w (alt j).2 := by
      ext i
      change (bits 0 i : ℝ) + (bits j i : ℝ) = (bits (alt j).1 i : ℝ) + (bits (alt j).2 i : ℝ)
      exact_mod_cast hs i
    have hm : midpoint ℝ (w 0) (w j) = midpoint ℝ (w (alt j).1) (w (alt j).2) := by
      simpa only [midpoint_eq_smul_add] using congrArg (fun x : V => (⅟ (2:ℝ)) • x) hsum
    let g := motion (vw a)
    have hmap (x y : V) : g (midpoint ℝ x y) = midpoint ℝ (g x) (g y) :=
      g.toIsometryEquiv.map_midpoint x y
    have hcp (i : I) : g (w i) ∈ P := by
      rw [← motion_P (vw a)]
      exact ⟨w i,w_mem i,rfl⟩
    have hz : midpoint ℝ (g (w (alt j).1)) (g (w (alt j).2)) ∈ E := by
      rw [← hmap, ← hm, ← he]
      exact ⟨_,midpoint_mem_segment _ _,rfl⟩
    have hc := h.1.2.left_mem_of_mem_openSegment (hcp _) (hcp _) hz
      (midpoint_mem_openSegment _ _)
    rw [← he] at hc
    obtain ⟨x,hx,hgx⟩ := hc
    obtain rfl := g.injective hgx
    have mx : w (alt j).1 ∈ affineSpan ℝ ({w 0,w j} : Set V) := by
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨q,_,hq⟩ := hx
      rw [← hq]
      exact AffineMap.lineMap_mem_affineSpan_pair q _ _
    have mv := AffineSubspace.vsub_mem_direction mx
      (mem_affineSpan ℝ (show w 0 ∈ ({w 0,w j} : Set V) by simp))
    rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub,
      Submodule.mem_span_singleton] at mv
    obtain ⟨r,hr⟩ := mv
    exact (only_two (Ne.symm hj0) hr).elim hc₀ hcj
  obtain ⟨h0,h1⟩ := edge_word j hspread
  refine ⟨((motion (ew j)).trans (motion (vw a))).toIsometryEquiv, ?_, ?_⟩
  · change (motion (vw a) ∘ motion (ew j)) '' P = P
    rw [image_comp, motion_P, motion_P]
  · change (motion (vw a) ∘ motion (ew j)) '' _ = _
    rw [image_comp, motion_segment,h0,h1,he]

lemma transitive_vertices : VertexTransitive P := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨b,rfl⟩ := extremePoints_convexHull_subset hy
  let f := (motion (vw a)).toIsometryEquiv
  let g := (motion (vw b)).toIsometryEquiv
  have hf : f (w 0) = w a := (motion_w _ _).trans (congrArg w (vertex_word a))
  have hg : g (w 0) = w b := (motion_w _ _).trans (congrArg w (vertex_word b))
  have hfP : f '' P = P := motion_P _
  have hgP : g '' P = P := motion_P _
  refine ⟨f.symm.trans g, ?_, ?_⟩
  · change (g ∘ f.symm) '' P = P
    have hinv : f.symm '' P = P := by
      calc
        f.symm '' P = f.symm '' (f '' P) := congrArg (fun s : Set V => f.symm '' s) hfP.symm
        _ = P := by rw [← image_comp]; simp
    rw [image_comp, hinv, hgP]
  · change g (f.symm (w a)) = w b
    rw [← hf,f.symm_apply_apply,hg]

lemma transitive_edges : EdgeTransitive P := by
  intro E F hE hF
  obtain ⟨f,hfP,hfE⟩ := move_edge hE
  obtain ⟨g,hgP,hgF⟩ := move_edge hF
  have inv_image (s : Set V) : f.symm '' (f '' s) = s := by
    rw [← image_comp]
    simp
  refine ⟨f.symm.trans g, ?_, ?_⟩
  · change (g ∘ f.symm) '' P = P
    have hi : f.symm '' P = P := by
      calc
        f.symm '' P = f.symm '' (f '' P) := congrArg (fun s : Set V => f.symm '' s) hfP.symm
        _ = P := inv_image P
    rw [image_comp, hi, hgP]
  · change (g ∘ f.symm) '' E = F
    rw [image_comp, ← hfE, inv_image, hgF]

def B : Set V := {x ∈ P | x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0}

lemma B_face : IsFace P B := by
  constructor
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
    obtain ⟨hx0,hx1,hx2⟩ := hx.2
    obtain ⟨hy0,hy1,hy2⟩ := hy.2
    change a*x 0+b*y 0=1 ∧ a*x 1+b*y 1=0 ∧ a*x 2+b*y 2=0
    rw [hx0,hx1,hx2,hy0,hy1,hy2]
    simpa using hab
  · refine ⟨fun x hx => hx.1, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx, ?_⟩
    have h0 : a*x 0+b*y 0=1 := hz.2.1
    have h1 : a*x 1+b*y 1=0 := hz.2.2.1
    have h2 : a*x 2+b*y 2=0 := hz.2.2.2
    exact ⟨boundary (box hx 0) (box hy 0) ha hb hab (Or.inr rfl) h0,
      boundary (box hx 1) (box hy 1) ha hb hab (Or.inl rfl) h1,
      boundary (box hx 2) (box hy 2) ha hb hab (Or.inl rfl) h2⟩

def good (i : I) : Prop := bits i 0 = 1 ∧ bits i 1 = 0 ∧ bits i 2 = 0

instance (i : I) : Decidable (good i) := by unfold good; infer_instance

lemma good_iff (i : I) : w i ∈ B ↔ good i := by
  change w i ∈ P ∧ ((bits i 0 : ℝ) = 1 ∧ (bits i 1 : ℝ) = 0 ∧
    (bits i 2 : ℝ) = 0) ↔ _
  simp [good,w_mem]

lemma B_corners (i : I) (hi : good i) : w i ∈ B.extremePoints ℝ :=
  corner_extreme B_face.2.subset ((good_iff i).2 hi)

lemma B_extreme {x : V} (hx : x ∈ B.extremePoints ℝ) :
    ∃ i : I, good i ∧ w i = x := by
  have hp := B_face.2.extremePoints_subset_extremePoints hx
  obtain ⟨i,rfl⟩ := extremePoints_convexHull_subset hp
  exact ⟨i,(good_iff i).1 hx.1,rfl⟩

lemma squared (a b : I) : dist (w a) (w b) ^ 2 = (spread a b : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, spread, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (j : I) : (bits j i : ℝ) = w j i := rfl
  by_cases hh : bits a i = bits b i
  · simp [hh, ← he]
  · simp only [hh, if_false, Nat.cast_one]
    rcases binary a i with ha | ha <;> rcases binary b i with hb | hb
    · exact (hh (by exact_mod_cast (he a).trans (ha.trans (hb.symm.trans (he b).symm)))).elim
    · norm_num [ha,hb]
    · norm_num [ha,hb]
    · exact (hh (by exact_mod_cast (he a).trans (ha.trans (hb.symm.trans (he b).symm)))).elim

lemma maps_extreme (g : V ≃ᵢ V) (hg : g '' B = B) {x : V}
    (hx : x ∈ B.extremePoints ℝ) : g x ∈ B.extremePoints ℝ := by
  refine ⟨hg ▸ ⟨x,hx.1,rfl⟩, ?_⟩
  intro u hu v hv hs
  rw [← hg] at hu hv
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := hv
  have he := image_openSegment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap u v
  change g '' openSegment ℝ u v = openSegment ℝ (g u) (g v) at he
  rw [← he] at hs
  obtain ⟨z,hz,hzx⟩ := hs
  obtain rfl := g.injective hzx
  exact congrArg g (hx.2 hu hv hz)

lemma bad : ¬ VertexTransitive B := by
  intro h
  obtain ⟨g,hg,hab⟩ := h (w 10) (B_corners 10 (by decide)) (w 24) (B_corners 24 (by decide))
  have ht (i : I) (hi : good i) (hd : spread 10 i = 4) :
      g (w i) = w 38 ∨ g (w i) = w 46 := by
    obtain ⟨j,hj,he⟩ := B_extreme (maps_extreme g hg (B_corners i hi))
    have hdist : spread 24 j = 4 := by
      have hh := congrArg (fun r : ℝ => r ^ 2) (g.dist_eq (w 10) (w i))
      rw [hab,← he,squared,squared,hd] at hh
      exact_mod_cast hh
    have hf : ∀ j, good j → spread 24 j = 4 → j = 38 ∨ j = 46 := by decide
    rcases hf j hj hdist with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  have hne (i j : I) (hij : i ≠ j) : g (w i) ≠ g (w j) :=
    g.injective.ne (w_injective.ne hij)
  rcases ht 46 (by decide) (by decide) with h46 | h46 <;>
    rcases ht 48 (by decide) (by decide) with h48 | h48 <;>
    rcases ht 52 (by decide) (by decide) with h52 | h52 <;>
    first
    | exact hne 46 48 (by decide) (h46.trans h48.symm)
    | exact hne 46 52 (by decide) (h46.trans h52.symm)
    | exact hne 48 52 (by decide) (h48.trans h52.symm)

end AffineBases

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322045.main) := by
  open AffineBases in
  intro h
  have hp : points.Nonempty := ⟨w 0, by
    rw [← Finset.mem_coe,coe_points]
    exact ⟨0,rfl⟩⟩
  have hu := h 8 points hp
  change VertexTransitive (convexHull ℝ (points : Set V)) ∧
    EdgeTransitive (convexHull ℝ (points : Set V)) →
    Uniform (convexHull ℝ (points : Set V)) at hu
  rw [coe_points] at hu
  exact bad ((hu ⟨transitive_vertices,transitive_edges⟩) B B_face
    ⟨w 10,(good_iff 10).2 (by decide)⟩).1
