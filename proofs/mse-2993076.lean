import OMAStatements.S_mse_2993076
open OMA.S_mse_2993076
namespace Pen

abbrev T := RobinsonTriangle
def sd : ℕ → List ℕ
| 0 => [1,2]
| 1 => [3,0]
| 2 => [5,6]
| 3 => [7,4]
| 4 => [7]
| 5 => [6]
| 6 => [1]
| 7 => [0]
| 8 => [7,4]
| _ => [5,6]
def st (l : List ℕ) := l.flatMap sd
def it : ℕ → List ℕ
| 0 => [7,8]
| n+1 => st (it n)
def out (x : ℕ) : List ℕ := if x=0 ∨ x=1 then [0] else if x=4 ∨ x=5 then [1] else []

noncomputable def mix (x y : ℝ) := x + (y-x) / Real.goldenRatio
noncomputable def cm (x y : ℂ) := x + (y-x) / Complex.ofReal Real.goldenRatio
@[simp] lemma cm_re (x y : ℂ) : (cm x y).re = mix x.re y.re := by
  unfold cm mix
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, div_eq_mul_inv]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re]
@[simp] lemma cm_im (x y : ℂ) : (cm x y).im = mix x.im y.im := by
  unfold cm mix
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, div_eq_mul_inv]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.sub_im]
lemma φpos : 0 < Real.goldenRatio := by
  unfold Real.goldenRatio
  positivity
lemma φgt : 1 < Real.goldenRatio := by
  unfold Real.goldenRatio
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg (5:ℝ)]
lemma mix_form (x y : ℝ) : mix x y = (1-Real.goldenRatio⁻¹)*x + Real.goldenRatio⁻¹*y := by
  unfold mix
  rw [div_eq_mul_inv]
  ring
lemma wpos : 0 < 1-Real.goldenRatio⁻¹ := by
  have h : Real.goldenRatio⁻¹ < 1 := (inv_lt_one₀ φpos).2 φgt
  linarith
lemma mix_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix x y := by
  rw [mix_form]
  exact add_nonneg (mul_nonneg wpos.le hx) (mul_nonneg (inv_nonneg.mpr φpos.le) hy)
lemma mix_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : mix x y = 0 ↔ x=0 ∧ y=0 := by
  rw [mix_form, add_eq_zero_iff_of_nonneg (mul_nonneg wpos.le hx) (mul_nonneg (inv_nonneg.mpr φpos.le) hy)]
  simp only [mul_eq_zero, ne_of_gt wpos, ne_of_gt (inv_pos.mpr φpos), false_or]
lemma mix_between {x y : ℝ} (h : x < y) : x < mix x y ∧ mix x y < y ∧ x < mix y x ∧ mix y x < y := by
  have hp := mul_pos (inv_pos.mpr φpos) (sub_pos.mpr h)
  have hq := mul_pos wpos (sub_pos.mpr h)
  simp only [mix_form]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hp,hq]

def upperT : T → Prop
| (_,a,b,c) => 0 ≤ a.im ∧ 0 ≤ b.im ∧ 0 ≤ c.im ∧ ¬ (a.im=0 ∧ b.im=0 ∧ c.im=0)
structure Seg where
  l : ℝ
  r : ℝ
  tag : ℕ
noncomputable def mkEdge (x y : ℝ) (i j : ℕ) : Seg := if x < y then ⟨x,y,i⟩ else ⟨y,x,j⟩
noncomputable def axis : T → List Seg
| (t,a,b,c) => by
  classical
  exact if a.im=0 ∧ b.im=0 then [mkEdge a.re b.re (if t then 8 else 2) (if t then 9 else 3)]
    else if a.im=0 ∧ c.im=0 then [mkEdge a.re c.re 6 7]
    else if b.im=0 ∧ c.im=0 then [mkEdge b.re c.re (if t then 4 else 0) (if t then 5 else 1)]
    else []
noncomputable def subSeg (s : Seg) : List Seg :=
  match sd s.tag with
  | [i,j] => let z := if s.tag=1 ∨ s.tag=2 ∨ s.tag=9 then mix s.r s.l else mix s.l s.r
             [⟨s.l,z,i⟩,⟨z,s.r,j⟩]
  | [i] => [⟨s.l,s.r,i⟩]
  | _ => []
lemma sub_t (a b c : ℂ) : subdivide (true,a,b,c) = [(true,c,cm a b,b),(false,cm a b,c,a)] := rfl
lemma sub_f (a b c : ℂ) : subdivide (false,a,b,c) = [(false,cm b c,c,a),(false,cm b a,cm b c,b),(true,cm b c,cm b a,a)] := rfl
lemma upper_step {t : T} (h : upperT t) : ∀ v ∈ subdivide t, upperT v := by
  rcases t with ⟨i,a,b,c⟩
  rcases h with ⟨ha,hb,hc,hz⟩
  have hap := mix_nn ha hb
  have hbq := mix_nn hb ha
  have hbr := mix_nn hb hc
  have za := mix_zero ha hb
  have zq := mix_zero hb ha
  have zr := mix_zero hb hc
  cases i <;> simp only [sub_t,sub_f,List.mem_cons,List.not_mem_nil,or_false] <;>
    intro v hv <;> rcases hv with rfl|rfl|rfl <;>
    simp only [upperT,cm_im,ha,hb,hc,hap,hbq,hbr,true_and,za,zq,zr] <;> tauto
lemma edge_pos (x y : ℝ) (i j : ℕ) (h : (mkEdge x y i j).l < (mkEdge x y i j).r) : x < y ∨ y < x := by
  unfold mkEdge at h
  split at h <;> tauto
set_option maxHeartbeats 1000000 in
lemma axis_step {t : T} (h : upperT t) (hp : ∀ e ∈ axis t, e.l < e.r) :
    ((subdivide t).flatMap axis).Perm ((axis t).flatMap subSeg) := by
  rcases t with ⟨i,a,b,c⟩
  rcases h with ⟨ha,hb,hc,hz⟩
  have za : (cm a b).im = 0 ↔ a.im = 0 ∧ b.im = 0 := by rw [cm_im, mix_zero ha hb]
  have zq : (cm b a).im = 0 ↔ b.im = 0 ∧ a.im = 0 := by rw [cm_im, mix_zero hb ha]
  have zr : (cm b c).im = 0 ↔ b.im = 0 ∧ c.im = 0 := by rw [cm_im, mix_zero hb hc]
  cases i <;> by_cases A : a.im=0 <;> by_cases B : b.im=0 <;> by_cases C : c.im=0
  all_goals try (exfalso; exact hz ⟨A,B,C⟩)
  all_goals simp only [sub_t,sub_f,axis,cm_re,za,zq,zr,A,B,C, List.flatMap_cons,List.flatMap_nil,
    true_and,and_true,false_and,and_false,if_true,if_false, Bool.false_eq_true,eq_self,List.nil_append,List.append_nil,
    List.mem_singleton,forall_eq] at hp ⊢
  all_goals try exact List.Perm.refl _
  all_goals
    rcases edge_pos _ _ _ _ hp with hlt|hlt <;>
      (obtain ⟨m1,m2,m3,m4⟩ := mix_between hlt
       simp [mkEdge, hlt, not_lt_of_gt hlt, m1,m2,m3,m4,not_lt_of_gt m1,not_lt_of_gt m2,not_lt_of_gt m3,not_lt_of_gt m4, subSeg, sd] <;>
         exact List.Perm.swap ..)

def reflT : T → T
| (i,a,b,c) => (i,star a, star b, star c)
@[simp] lemma cm_star (a b : ℂ) : star (cm a b) = cm (star a) (star b) := by
  simp only [cm,Complex.star_def,map_add,map_div₀,map_sub,Complex.conj_ofReal]
lemma refl_sub (t : T) : (subdivide t).map reflT = subdivide (reflT t) := by
  rcases t with ⟨i,a,b,c⟩
  cases i <;> simp [sub_t,sub_f,reflT]
lemma refl_inv (t : T) : reflT (reflT t) = t := by
  rcases t with ⟨i,a,b,c⟩
  simp [reflT]
lemma reflV (j : ℕ) (hj : j ≤ 10) : star (seedVertex j) = seedVertex (10-j) := by
  have h : ((10-j : ℕ) : ℝ) * Real.pi / 5 = 2*Real.pi - (j:ℝ)*Real.pi/5 := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  apply Complex.ext <;> simp [seedVertex,h]
noncomputable def upSeed : List T := [(true,0,seedVertex 0,seedVertex 1), (true,0,seedVertex 2,seedVertex 1),
  (true,0,seedVertex 2,seedVertex 3), (true,0,seedVertex 4,seedVertex 3), (true,0,seedVertex 4,seedVertex 5)]
lemma seed_split : seed = upSeed ++ (upSeed.map reflT).reverse := by
  simp [upSeed, reflT, reflV, seed, List.range_succ]
noncomputable def upPatch : ℕ → List T
| 0 => upSeed
| n+1 => (upPatch n).flatMap subdivide
lemma patch_split (n : ℕ) : (patch n).Perm (upPatch n ++ (upPatch n).map reflT) := by
  induction n with
  | zero =>
    rw [patch,upPatch,seed_split]
    exact (List.reverse_perm _).append_left _
  | succ n ih =>
    rw [upPatch,patch]
    refine (ih.flatMap_right subdivide).trans ?_
    rw [List.flatMap_append,List.map_flatMap,List.flatMap_map]
    simp only [refl_sub]
    exact List.Perm.refl _
lemma refl_mem (n : ℕ) (t : T) (h : t ∈ patch n) : reflT t ∈ patch n := by
  have hp := (patch_split n).mem_iff.mp h
  apply (patch_split n).mem_iff.mpr
  rcases List.mem_append.mp hp with hp|hp
  · exact List.mem_append_right _ (List.mem_map_of_mem hp)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    rw [refl_inv]
    exact List.mem_append_left _ hs
lemma v0 : seedVertex 0 = 1 := by
  apply Complex.ext <;> simp [seedVertex]
lemma v5 : seedVertex 5 = -1 := by
  apply Complex.ext <;> simp [seedVertex]
lemma vi (j : ℕ) (h0 : 0 < j) (h5 : j < 5) : 0 < (seedVertex j).im := by
  change 0 < Real.sin ((j:ℝ) * Real.pi / 5)
  have a : (0:ℝ) < j := by exact_mod_cast h0
  have b : (j:ℝ) < 5 := by exact_mod_cast h5
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_pos (sub_pos.mpr b) Real.pi_pos])
noncomputable def segs : ℕ → List Seg
| 0 => [⟨-1,0,7⟩,⟨0,1,8⟩]
| n+1 => (segs n).flatMap subSeg
lemma up_seed (t : T) (h : t ∈ upSeed) : upperT t := by
  have h1 := vi 1 (by decide) (by decide)
  have h2 := vi 2 (by decide) (by decide)
  have h3 := vi 3 (by decide) (by decide)
  have h4 := vi 4 (by decide) (by decide)
  simp only [upSeed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [upperT,v0,v5,h1.le,h2.le,h3.le,h4.le,h1.ne',h2.ne',h3.ne',h4.ne']
lemma axis_seed : (upSeed.flatMap axis).Perm (segs 0) := by
  have h1 := vi 1 (by decide) (by decide)
  have h2 := vi 2 (by decide) (by decide)
  have h3 := vi 3 (by decide) (by decide)
  have h4 := vi 4 (by decide) (by decide)
  norm_num [upSeed,segs,axis,mkEdge,v0,v5,h1.ne',h2.ne',h3.ne',h4.ne']
  exact List.Perm.swap ..
set_option maxHeartbeats 1000000 in
lemma subSeg_good (s : Seg) (h : s.l < s.r) :
    (∀ e ∈ subSeg s, s.l ≤ e.l ∧ e.l < e.r ∧ e.r ≤ s.r) ∧ (subSeg s).Pairwise (fun a b => a.r ≤ b.l) := by
  rcases s with ⟨l,r,i⟩
  change l < r at h
  obtain ⟨m1,m2,m3,m4⟩ := mix_between h
  rcases i with _|_|_|_|_|_|_|_|_|_|i <;>
    simp [subSeg,sd,h,m1,m2,m3,m4,m1.le,m2.le,m3.le,m4.le]
lemma segs_good (n : ℕ) :
    (∀ e ∈ segs n, e.l < e.r) ∧ (segs n).Pairwise (fun a b => a.r ≤ b.l) := by
  induction n with
  | zero => norm_num [segs]
  | succ n ih =>
    obtain ⟨hpos,hs⟩ := ih
    rw [segs]
    constructor
    · intro e hm
      obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp hm
      exact ((subSeg_good s (hpos s hs)).1 e he).2.1
    · rw [List.pairwise_flatMap]
      refine ⟨fun s h => (subSeg_good s (hpos s h)).2, ?_⟩
      have H : (segs n).Pairwise (fun s t => s ∈ segs n → t ∈ segs n → ∀ x ∈ subSeg s, ∀ y ∈ subSeg t, x.r ≤ y.l) := by
        apply hs.imp
        intro s t hst hsm htm x hx y hy
        exact (((subSeg_good s (hpos s hsm)).1 x hx).2.2.trans hst).trans ((subSeg_good t (hpos t htm)).1 y hy).1
      exact H.imp_of_mem (fun hsm htm H => H hsm htm)
lemma tags_sub (s : Seg) : (subSeg s).map Seg.tag = sd s.tag := by
  rcases s with ⟨l,r,i⟩
  rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
lemma tags (n : ℕ) : (segs n).map Seg.tag = it n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segs,it,st,← ih,List.map_flatMap,List.flatMap_map]
    simp only [tags_sub]
lemma upper_patch (n : ℕ) (t : T) (ht : t ∈ upPatch n) : upperT t := by
  induction n generalizing t with
  | zero => exact up_seed t ht
  | succ n ih =>
    rw [upPatch,List.mem_flatMap] at ht
    obtain ⟨s,hs,ht⟩ := ht
    exact upper_step (ih _ hs) _ ht
lemma axis_patch (n : ℕ) : ((upPatch n).flatMap axis).Perm (segs n) := by
  induction n with
  | zero => exact axis_seed
  | succ n ih =>
    rw [segs,upPatch,List.flatMap_assoc]
    apply List.Perm.trans _ (ih.flatMap_right subSeg)
    rw [List.flatMap_assoc]
    have H : ∀ t ∈ upPatch n, ((subdivide t).flatMap axis).Perm ((axis t).flatMap subSeg) := by
      intro t ht
      apply axis_step (upper_patch n t ht)
      intro e he
      exact (segs_good n).1 e (ih.mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,he⟩))
    generalize upPatch n = l at H ⊢
    induction l with
    | nil => rfl
    | cons a l ih =>
      exact (H a (by simp)).append (ih (fun t ht => H t (by simp [ht])))

noncomputable def ent : T → Option (ℝ × ℕ)
| (t,a,b,c) => by
  classical
  exact if 0 < a.im ∧ b.im=0 ∧ c.im=0 then some ((b.re+c.re)/2,if t then 1 else 0) else none
noncomputable def segEnt (s : Seg) : List (ℝ × ℕ) := (out s.tag).map fun d => ((s.l+s.r)/2,d)
lemma ent_axis (t : T) (h : upperT t) : (axis t).flatMap segEnt = (ent t).toList := by
  rcases t with ⟨i,a,b,c⟩
  rcases h with ⟨ha,hb,hc,hz⟩
  cases i <;> by_cases A : a.im=0 <;> by_cases B : b.im=0 <;> by_cases C : c.im=0
  all_goals try (exfalso; exact hz ⟨A,B,C⟩)
  all_goals have AP : a.im=0 ∨ 0<a.im := ha.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr
  all_goals simp [axis,ent,A,B,C,mkEdge,segEnt,out,AP.resolve_left] <;> split <;> simp [add_comm]
lemma k_unique (l : List (ℝ × ℕ)) (h : l.Pairwise fun a b => a.1 < b.1) (a b : ℝ × ℕ) (ha : a ∈ l) (hb : b ∈ l) (he : a.1 = b.1) : a=b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|hax
    · rcases List.mem_cons.mp hb with rfl|hbx
      · rfl
      · exact (ne_of_lt (hh _ hbx) he).elim
    · rcases List.mem_cons.mp hb with rfl|hbx
      · exact (ne_of_lt (hh _ hax) he.symm).elim
      · exact ih ht hax hbx
lemma sort_eq (l r : List (ℝ × ℕ)) (p : l.Perm r) (hs : r.Pairwise fun a b => a.1 < b.1) :
    l.mergeSort (fun a b => decide (a.1 ≤ b.1)) = r := by
  classical
  have pp := (List.mergeSort_perm l (fun a b => decide (a.1 ≤ b.1))).trans p
  have hh : (l.mergeSort (fun a b => decide (a.1 ≤ b.1))).Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun (a b : ℝ × ℕ) => decide (a.1 ≤ b.1))
      (by simp only [decide_eq_true_eq]; exact fun a b c => le_trans)
      (by intro a b; simp [le_total]) l
  exact pp.eq_of_pairwise (fun a b ha hb h1 h2 => k_unique r hs a b (pp.mem_iff.mp ha) hb (le_antisymm h1 h2)) hh (hs.imp fun h => h.le)
lemma segEnt_order (l : List Seg) (hp : ∀ e ∈ l, e.l < e.r) (hs : l.Pairwise fun a b => a.r ≤ b.l) :
    (l.flatMap segEnt).Pairwise (fun a b => a.1 < b.1) := by
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro e he
    unfold segEnt out
    split
    · simp
    · split <;> simp
  · have H : l.Pairwise (fun a b => a ∈ l → b ∈ l → ∀ x ∈ segEnt a, ∀ y ∈ segEnt b, x.1 < y.1) := by
      apply hs.imp
      intro a b hab ha hb x hx y hy
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
      have h1 := hp a ha
      have h2 := hp b hb
      change (a.l+a.r)/2 < (b.l+b.r)/2
      linarith
    exact H.imp_of_mem (fun ha hb H => H ha hb)
lemma ent_lower (n : ℕ) : ((upPatch n).map reflT).filterMap ent = [] := by
  rw [List.filterMap_map]
  have H : (upPatch n).filterMap (ent ∘ reflT) = (upPatch n).filterMap (fun _ => none) := by
    apply List.filterMap_congr
    intro t ht
    have hp := upper_patch n t ht
    rcases t with ⟨i,a,b,c⟩
    rcases hp with ⟨ha,hb,hc,h⟩
    simp [ent,reflT,not_lt_of_ge ha]
  simpa using H
lemma up_ent (n : ℕ) : ((upPatch n).filterMap ent).Perm ((segs n).flatMap segEnt) := by
  apply List.Perm.trans _ ((axis_patch n).flatMap_right segEnt)
  rw [List.flatMap_assoc]
  have H : ∀ t ∈ upPatch n, (axis t).flatMap segEnt = (ent t).toList := fun t ht => ent_axis t (upper_patch n t ht)
  generalize upPatch n = l at H ⊢
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,H t (by simp)]
    have P := ih (fun t ht => H t (by simp [ht]))
    cases h : ent t with
    | none => simpa [h] using P
    | some z => simpa [h] using P.cons z
lemma geometry (n : ℕ) : bisectedWord n = (it n).flatMap out := by
  classical
  unfold bisectedWord
  let e : T → Option (ℝ × ℕ) := fun (t,a,b,c) =>
    if 0 < a.im ∧ b.im=0 ∧ c.im=0 ∧ (t,star a,b,c) ∈ patch n then some ((b.re+c.re)/2,if t then 1 else 0) else none
  change ((patch n).filterMap e |>.mergeSort fun p q => decide (p.1 ≤ q.1)).map Prod.snd = _
  have E : (patch n).filterMap e = (patch n).filterMap ent := by
    apply List.filterMap_congr
    intro t ht
    have hr := refl_mem n t ht
    rcases t with ⟨i,a,b,c⟩
    by_cases h : 0 < a.im ∧ b.im=0 ∧ c.im=0
    · obtain ⟨ha,hb,hc⟩ := h
      have hs (z : ℂ) (hz : z.im=0) : star z = z := Complex.conj_eq_iff_im.mpr hz
      have H : (i,star a,b,c) ∈ patch n := by simpa only [reflT,hs b hb,hs c hc] using hr
      simp only [e,ent,ha,hb,hc,H,true_and,if_true]
    · have H : ¬ (0 < a.im ∧ b.im=0 ∧ c.im=0 ∧ (i,star a,b,c) ∈ patch n) :=
        fun ⟨ha,hb,hc,_⟩ => h ⟨ha,hb,hc⟩
      simp only [e,ent,h,H,if_false]
  rw [E]
  have P := (patch_split n).filterMap ent
  rw [List.filterMap_append, ent_lower, List.append_nil] at P
  rw [sort_eq _ _ (P.trans (up_ent n)) (segEnt_order _ (segs_good n).1 (segs_good n).2)]
  rw [← tags, List.flatMap_map, List.map_flatMap]
  simp [segEnt,List.map_map,Function.comp_def]

inductive G where | a | b | c | d | e
def tile : G → List ℕ
| .a => [5,6,1,2,0,7,3,0]
| .b => [5,6,1,3,0]
| .c => [7,4,1,2,0,7,3,0]
| .d => [5,6,1,2,0]
| .e => [7,4,1,2,6,1,3,0]
def num : G → ℕ
| .b | .d => 1
| _ => 0
def gs : G → List G
| .a => [.b,.e,.a]
| .b => [.b,.c]
| .c => [.d,.e,.a]
| .d => [.b,.e]
| .e => [.d,.e,.c]
def enc (l : List G) := l.flatMap tile
lemma enc_step (l : List G) : [5,6] ++ st (st (enc l)) = enc (l.flatMap gs) ++ [5,6] := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz : [5,6] ++ st (st (tile z)) = enc (gs z) ++ [5,6] := by cases z <;> rfl
    calc
      [5,6] ++ st (st (enc (z::l))) = ([5,6] ++ st (st (tile z))) ++ st (st (enc l)) := by
        simp [enc, st, List.flatMap_append]
      _ = enc ((z::l).flatMap gs) ++ [5,6] := by
        rw [hz,List.append_assoc,ih]
        simp [enc,List.append_assoc]

def f (x : ℕ) : List ℕ := if x=0 then [0,1] else [0]
def psi (x : ℕ) : List ℕ := if x=0 then [0] else [0,1]
def f2 (x : ℕ) := (f x).flatMap f
def rot (x : ℕ) : List ℕ := if x=0 then [1,0,0] else [1,0]
def ret (x : ℕ) : List ℕ := if x=0 then [1,0,0,0] else [1,0,0]
lemma grow (n : ℕ) : ∃ a t, fibonacciIterate (n+1) = fibonacciIterate n ++ a::t := by
  induction n with
  | zero => exact ⟨1, [], rfl⟩
  | succ n ih =>
    obtain ⟨a,t,h⟩ := ih
    change ∃ b u, (fibonacciIterate (n+1)).flatMap f = (fibonacciIterate (n+1)) ++ b::u
    have z : (fibonacciIterate (n+1)).flatMap f = (fibonacciIterate (n+1)) ++ (a::t).flatMap f := by
      conv_lhs => rw [h]
      simp only [List.flatMap_append]
      rfl
    rw [z]
    by_cases ha : a=0 <;> simp [f,ha]
lemma extend (w : List ℕ) (h : ∃ n, w <:+: fibonacciIterate n) : ∃ a n, (w ++ [a]) <:+: fibonacciIterate n := by
  obtain ⟨n,p,t,ht⟩ := h
  cases t with
  | nil =>
    obtain ⟨a,u,hu⟩ := grow n
    refine ⟨a,n+1,p,u,?_⟩
    rw [List.append_nil] at ht
    rw [hu,← ht]
    simp [List.append_assoc]
  | cons a u => exact ⟨a,n,p,u,by simpa [List.append_assoc] using ht⟩
lemma fib_step (n : ℕ) : (fibonacciIterate n).flatMap f2 = fibonacciIterate (n+2) := by
  change _ = ((fibonacciIterate n).flatMap f).flatMap f
  rw [List.flatMap_assoc]
  rfl
lemma rot_eq (w : List ℕ) : w.flatMap f2 ++ [0] = [0] ++ w.flatMap rot := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    by_cases ha : a=0 <;> simp [f2,f,rot,ha]
lemma ret_eq (w : List ℕ) : (w.flatMap f2).flatMap psi ++ [0,0] = [0,0] ++ w.flatMap ret := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc, ih]
    by_cases ha : a=0 <;> simp [f2,f,psi,ret,ha]
lemma pre_cons {α : Type} (p : List α) {x y : List α} (h : x <+: y) : p++x <+: p++y := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z, by rw [List.append_assoc,hz]⟩
lemma rot_fib (w : List ℕ) (h : ∃ n, w <:+: fibonacciIterate n) : ∃ n, w.flatMap rot <:+: fibonacciIterate n := by
  obtain ⟨a,n,han⟩ := extend w h
  refine ⟨n+2, ?_⟩
  have hh := han.flatMap f2
  rw [fib_step, List.flatMap_append] at hh
  have ha : [0] <+: [a].flatMap f2 := by by_cases hz : a=0 <;> simp [f2,f,hz]
  have H := (pre_cons (w.flatMap f2) ha).isInfix.trans hh
  rw [rot_eq] at H
  exact List.infix_append_right.trans H
lemma ret_fib (w : List ℕ) (h : ∃ n, w <:+: fibonacciIterate n) : ∃ n, w.flatMap ret <:+: (fibonacciIterate n).flatMap psi := by
  obtain ⟨a,n,han⟩ := extend w h
  refine ⟨n+2, ?_⟩
  have hh := (han.flatMap f2).flatMap psi
  rw [fib_step, List.flatMap_append, List.flatMap_append] at hh
  have ha : [0,0] <+: ([a].flatMap f2).flatMap psi := by by_cases hz : a=0 <;> simp [f2,f,psi,hz]
  have H := (pre_cons ((w.flatMap f2).flatMap psi) ha).isInfix.trans hh
  rw [ret_eq] at H
  exact List.infix_append_right.trans H
lemma num_gs (l : List G) : (l.flatMap gs).map num = (l.map num).flatMap rot := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [List.flatMap_cons,List.map_append,List.map_cons,ih]; cases z <;> rfl
lemma enc_out (l : List G) : (enc l).flatMap out = (l.map num).flatMap ret := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [enc,List.flatMap_cons,List.flatMap_append,List.map_cons] at ih ⊢; rw [ih]; cases z <;> rfl
lemma fib_digits (n : ℕ) (b : ℕ) (hb : b ∈ fibonacciIterate n) : b=0 ∨ b=1 := by
  cases n with
  | zero => exact Or.inl (by simpa [fibonacciIterate] using hb)
  | succ n =>
    simp only [fibonacciIterate,List.mem_flatMap] at hb
    obtain ⟨x,hx,hb⟩ := hb
    split at hb
    · simpa using hb
    · exact Or.inl (by simpa using hb)
lemma model (n : ℕ) : ∃ l : List G, it (2*n+2) <:+: enc l ∧ ∃ m, l.map num <:+: fibonacciIterate m := by
  induction n with
  | zero =>
    exact ⟨[.d,.c], ⟨[5,6], [4,1,2,0,7,3,0], rfl⟩, 2, ⟨[0], [], rfl⟩⟩
  | succ n ih =>
    obtain ⟨l,hl,h⟩ := ih
    obtain ⟨a,m,hm⟩ := extend _ h
    let g : G := if a=0 then .a else .b
    have hn : num g = a := by
      obtain ⟨p,t,ht⟩ := hm
      have ha : a ∈ fibonacciIterate m := by rw [← ht]; simp
      rcases fib_digits m a ha with ha|ha <;> simp [g,ha,num]
    refine ⟨(l ++ [g]).flatMap gs, ?_, ?_⟩
    · rw [show 2*(n+1)+2=2*n+2+1+1 by omega, it, it]
      have H := (hl.flatMap sd).flatMap sd
      change st (st (it (2*n+2))) <:+: st (st (enc l)) at H
      apply H.trans List.infix_append_right |>.trans
      rw [enc_step, List.flatMap_append, List.flatMap_singleton]
      have hg (z : G) : [5,6] <+: enc (gs z) := by cases z <;> exact ⟨_, rfl⟩
      simpa only [enc,List.flatMap_append] using (pre_cons (enc (l.flatMap gs)) (hg g)).isInfix
    · rw [num_gs, List.map_append, List.map_singleton,hn]
      exact rot_fib _ ⟨m,hm⟩

def cand (n : ℕ) := (fibonacciIterate n).flatMap psi
lemma fib_mono {a b : ℕ} (h : a ≤ b) : fibonacciIterate a <+: fibonacciIterate b := by
  induction b with
  | zero =>
    have H : a=0 := by omega
    subst a
    exact List.prefix_rfl
  | succ b ih =>
    by_cases H : a=b+1
    · subst a
      exact List.prefix_rfl
    · obtain ⟨c,t,ht⟩ := grow b
      exact (ih (by omega)).trans ⟨c::t,ht.symm⟩
lemma f_length (n : ℕ) : n+1 ≤ (fibonacciIterate n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,t,ht⟩ := grow n
    rw [ht,List.length_append,List.length_cons]
    omega
lemma psi_length (l : List ℕ) : l.length ≤ (l.flatMap psi).length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_cons,List.length_append]
    have H : 1 ≤ (psi a).length := by unfold psi; split <;> decide
    omega
lemma cand_at (n i : ℕ) (hi : i < (cand n).length) : (cand n)[i]?.getD 0 = a221150 i := by
  have h2 : i < (cand (i+1)).length := by
    have h := (f_length (i+1)).trans (psi_length (fibonacciIterate (i+1)))
    change i < ((fibonacciIterate (i+1)).flatMap psi).length
    omega
  change (cand n)[i]?.getD 0 = (cand (i+1))[i]?.getD 0
  rcases le_total n (i+1) with h|h
  · obtain ⟨t,ht⟩ := (fib_mono h).flatMap psi
    change cand n ++ t = cand (i+1) at ht
    rw [← ht,List.getElem?_append_left hi]
  · obtain ⟨t,ht⟩ := (fib_mono h).flatMap psi
    change cand (i+1) ++ t = cand n at ht
    rw [← ht,List.getElem?_append_left h2]
lemma from_cand (w : List ℕ) (n : ℕ) (h : w <:+: cand n) :
    ∃ k : ℕ, w = List.ofFn (fun i : Fin w.length => a221150 (k+i.val)) := by
  obtain ⟨p,t,ht⟩ := h
  refine ⟨p.length, List.ext_getElem (by simp) ?_⟩
  intro i hi hj
  rw [List.getElem_ofFn]
  have H : p.length+i < (cand n).length := by
    rw [← ht]
    simp only [List.length_append]
    omega
  rw [← cand_at n _ H, ← ht, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  rfl
end Pen

theorem OMA.solution : type_of% @OMA.S_mse_2993076.main := by
  intro n hn
  rw [Pen.geometry]
  obtain ⟨m,hm⟩ := hn
  cases m with
  | zero =>
    have hz : n=0 := by omega
    subst n
    exact ⟨0,rfl⟩
  | succ m =>
    rw [show n=2*m+2 by omega]
    obtain ⟨l,hl,hm⟩ := Pen.model m
    obtain ⟨k,hk⟩ := Pen.ret_fib _ hm
    apply Pen.from_cand _ k
    have H := hl.flatMap Pen.out
    rw [Pen.enc_out] at H
    exact H.trans hk