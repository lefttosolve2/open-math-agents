import OMAStatements.S_mo_311641
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

open OMA.S_mo_311641
open Finset hiding val
namespace SignCells
variable {n : ℕ} {L : Lines n} {v : Col n} {s : Finset (Fin n)}

lemma affine (l : Line) (x y : Pt) (a b : ℝ) (h : a + b = 1) :
    val l (a • x + b • y) = a * val l x + b * val l y := by
  simp [val]
  linear_combination -l.2.2 * h

lemma sideOpen (l : Line) (b : Bool) : IsOpen (side l b) := by
  have h : Continuous (val l) := by unfold val; fun_prop
  cases b
  · exact isOpen_lt h continuous_const
  · exact isOpen_lt continuous_const h

lemma sideConvex (l : Line) (c : Bool) : Convex ℝ (side l c) := by
  intro x hx y hy a b ha hb h
  cases c
  · change val l x < 0 at hx
    change val l y < 0 at hy
    change val l _ < 0
    rw [affine l x y a b h]
    rcases ha.eq_or_lt with e|e
    · rw [← e, zero_add] at h
      simpa [← e, h] using hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg e hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  · change 0 < val l x at hx
    change 0 < val l y at hy
    change 0 < val l _
    rw [affine l x y a b h]
    rcases ha.eq_or_lt with e|e
    · rw [← e, zero_add] at h
      simpa [← e, h] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)

lemma small : fits L s v ↔ ∀ t ⊆ s, t.card ≤ 3 → fits L t v := by
  constructor
  · rintro ⟨p,hp⟩ t ht _
    exact ⟨p,fun i hi => hp i (ht hi)⟩
  intro h
  have hdim : Module.finrank ℝ Pt = 2 := by simp [Pt, Module.finrank_prod]
  have he : (⋂ i ∈ s, side (L i) (v i)).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => sideConvex _ _)
    intro t ht hc
    rw [hdim] at hc
    obtain ⟨p,hp⟩ := h t ht hc
    exact ⟨p,Set.mem_iInter₂.mpr hp⟩
  obtain ⟨p,hp⟩ := he
  exact ⟨p,Set.mem_iInter₂.mp hp⟩


lemma decode_eq (L : Lines n) : regions L = decode (table L) := by
  ext v
  constructor
  · rintro ⟨p,h⟩ t
    exact ⟨p,fun i => h _ (mem_univ _)⟩
  intro h
  apply small.mpr
  intro t _ hc
  obtain ⟨p,hp⟩ := h ⟨t,hc⟩
  exact ⟨p,fun i hi => hp ⟨i,hi⟩⟩

lemma count_eq (n : ℕ) : I n = tableCount n := by
  unfold I tableCount
  congr 1
  ext O
  constructor
  · rintro ⟨L,hL,rfl⟩
    exact ⟨table L,⟨L,hL,rfl⟩,by rw [decode_eq]⟩
  rintro ⟨T,⟨L,hL,rfl⟩,rfl⟩
  exact ⟨L,hL,by rw [decode_eq]⟩

lemma move {U : Set Pt} (hu : IsOpen U) (f : ℝ → Pt)
    (hf : Continuous f) (h : f 0 ∈ U) : ∃ t : ℝ, 0 < t ∧ f t ∈ U := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (hu.preimage hf) 0 h
  refine ⟨r/2,half_pos hr,hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

lemma off {U : Set Pt} (hu : IsOpen U) (hne : U.Nonempty) (l : Line)
    (hl : l.1 ≠ 0 ∨ l.2.1 ≠ 0) : (U ∩ {p | val l p ≠ 0}).Nonempty := by
  obtain ⟨p,hp⟩ := hne
  by_cases hz : val l p = 0
  · rcases hl with a|a
    · obtain ⟨t,ht,hq⟩ := move hu (fun t => (p.1+t,p.2)) (by fun_prop) (by simpa)
      refine ⟨_,hq,?_⟩
      change val l (p.1+t,p.2) ≠ 0
      have h : val l (p.1+t,p.2) = val l p + l.1*t := by simp [val]; ring
      rw [h,hz,zero_add]
      exact mul_ne_zero a ht.ne'
    · obtain ⟨t,ht,hq⟩ := move hu (fun t => (p.1,p.2+t)) (by fun_prop) (by simpa)
      refine ⟨_,hq,?_⟩
      change val l (p.1,p.2+t) ≠ 0
      have h : val l (p.1,p.2+t) = val l p + l.2.1*t := by simp [val]; ring
      rw [h,hz,zero_add]
      exact mul_ne_zero a ht.ne'
  exact ⟨p,hp,hz⟩

lemma avoid (g : generic L) (t : Finset (Fin n)) {U : Set Pt}
    (hu : IsOpen U) (hne : U.Nonempty) : ∃ p ∈ U, ∀ i ∈ t, val (L i) p ≠ 0 := by
  induction t using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨p,hp⟩ := hne
    exact ⟨p,hp,by simp⟩
  | @insert i t _ ih =>
    have ho : IsOpen {p | val (L i) p ≠ 0} :=
      isOpen_ne_fun (by unfold val; fun_prop) continuous_const
    obtain ⟨p,⟨hp,hi⟩,ht⟩ := ih (hu.inter ho) (off hu hne _ (g.1 i))
    refine ⟨p,hp,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    exact ht j hj


lemma extend (g : generic L) : occurs (regions L) s v ↔ fits L s v := by
  constructor
  · rintro ⟨w,⟨p,hp⟩,hw⟩
    exact ⟨p,fun i hi => (hw i hi) ▸ hp i (mem_univ i)⟩
  rintro ⟨q,hq⟩
  have ho : IsOpen (⋂ i ∈ s, side (L i) (v i)) :=
    isOpen_biInter_finset (fun i _ => sideOpen _ _)
  obtain ⟨p,hp,h⟩ := avoid g univ ho ⟨q,Set.mem_iInter₂.mpr hq⟩
  let w : Col n := fun i => decide (0 < val (L i) p)
  refine ⟨w,⟨p,?_⟩,?_⟩
  · intro i _
    rcases lt_or_gt_of_ne (h i (mem_univ i)) with hl|hl
    · simpa [side,w,not_lt.mpr hl.le] using hl
    · simpa [side,w,hl]
  intro i hi
  have hv := Set.mem_iInter₂.mp hp i hi
  cases e : v i
  · rw [e] at hv
    change val (L i) p < 0 at hv
    simp [w,not_lt.mpr hv.le]
  · rw [e] at hv
    change 0 < val (L i) p at hv
    simp [w,hv]

lemma allCells (g : generic L) : check (regions L) L := by
  refine ⟨g,?_,?_⟩
  · obtain ⟨w,hw,_⟩ := (extend (v := fun _ => false) (s := ∅) g).mpr
      ⟨(0,0),by simp⟩
    exact ⟨w,hw⟩
  intro j _ v _
  exact (extend g).trans small

lemma recognize {C : Set (Col n)} (h : check C L) : C = regions L := by
  ext v
  have aux : ∀ j ≤ n, occurs C (initialRows n j) v ↔ fits L (initialRows n j) v := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨w,hw⟩ := h.2.1
      exact iff_of_true ⟨w,hw,by simp [initialRows]⟩ ⟨(0,0),by simp [initialRows]⟩
    | succ j ih =>
      have sub : initialRows n j ⊆ initialRows n (j+1) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
      have step := h.2.2 j hj v
      constructor
      · rintro ⟨w,hw,he⟩
        exact small.mpr ((step ⟨w,hw,fun i hi => he i (sub hi)⟩).mp ⟨w,hw,he⟩)
      rintro ⟨p,hp⟩
      have hprev := (ih (Nat.le_of_succ_le hj)).mpr ⟨p,fun i hi => hp i (sub hi)⟩
      exact (step hprev).mpr (small.mp ⟨p,hp⟩)
  have last := aux n le_rfl
  have e : initialRows n n = univ := by ext i; simp [initialRows,i.isLt]
  rw [e] at last
  constructor
  · exact fun hv => last.mp ⟨v,hv,fun _ _ => rfl⟩
  intro hv
  obtain ⟨w,hw,he⟩ := last.mpr hv
  exact (show w = v from funext fun i => he i (mem_univ i)) ▸ hw

end SignCells

theorem OMA.solution : type_of% @OMA.S_mo_311641.main := by
  refine ⟨SignCells.count_eq,fun _ L => SignCells.decode_eq L,?_⟩
  intro n m G L
  constructor
  · rintro ⟨g,inj,e⟩
    exact ⟨inj,e.symm ▸ SignCells.allCells g⟩
  rintro ⟨inj,h⟩
  exact ⟨h.1,inj,SignCells.recognize h⟩

