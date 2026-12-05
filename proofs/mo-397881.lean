import OMAStatements.S_mo_397881
import Mathlib

/-!
This is an executable test for convexity of the union of finitely many
polyhedral cones, including cones with lineality. Its input is the list of
defining homogeneous inequalities for each cone. Its output concerns all real
points, even when the coefficients supplied to the algorithm are rational.
The correctness theorem works over any ordered field embedded in an ordered
extension. In particular rational input has the same verdict over ℚ and ℝ.
The real-coefficient version assumes exact field arithmetic and comparisons.
The number of inequality choices and projected inequalities can grow exponentially.
For each pair of input cones choose one failed inequality in every cone and
test the resulting linear system in x and y. Its solutions certify that x and
y are in the union and x+y is outside. Homogeneity permits normalizing all
the chosen violations to at most -1. Feasibility is decided by eliminating
one coordinate at a time. Each positive-coefficient lower bound is paired
with each negative-coefficient upper bound. No position, pointedness,
dimension, or fan-intersection assumptions are needed.
-/

namespace SupportTest
open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable (φ : F →+* E)

structure Row (F : Type*) (n : ℕ) where
  c : F
  a : Fin n → F

def Row.eval (r : Row F n) (x : Fin n → E) : E := φ r.c + ∑ i, φ (r.a i)*x i

def Row.tail (r : Row F (n+1)) : Row F n := ⟨r.c,fun i => r.a i.succ⟩
def Row.bound (r : Row F (n+1)) : Row F n :=
  ⟨-r.c/r.a 0,fun i => -r.a i.succ/r.a 0⟩
def Row.minus (u v : Row F n) : Row F n := ⟨u.c-v.c,fun i => u.a i-v.a i⟩

theorem eval_cons (r : Row F (n+1)) (x : Fin n → E) (t : E) :
    r.eval φ (Fin.cons t x) = φ (r.a 0)*t + r.tail.eval φ x := by
  simp [Row.eval,Row.tail,Fin.sum_univ_succ]; ring

theorem eval_bound (r : Row F (n+1)) (x : Fin n → E) :
    r.bound.eval φ x = -r.tail.eval φ x/φ (r.a 0) := by
  simp only [Row.eval,Row.bound,Row.tail,map_div₀,map_neg]
  simp_rw [div_mul_eq_mul_div,neg_mul]; rw [← sum_div,sum_neg_distrib]
  ring

theorem eval_minus (r s : Row F n) (x : Fin n → E) :
    (r.minus s).eval φ x = r.eval φ x-s.eval φ x := by
  simp [Row.eval,Row.minus,sub_mul,sum_sub_distrib]; ring

def project (rs : List (Row F (n+1))) : List (Row F n) :=
  ((rs.filter fun r => r.a 0 == 0).map Row.tail) ++
  (rs.filter fun r => 0 < r.a 0).flatMap fun l =>
    (rs.filter fun r => r.a 0 < 0).map fun u => u.bound.minus l.bound

theorem interval_fit (ls us : List E) (h : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u) :
    ∃ t : E, (∀ l ∈ ls, l ≤ t) ∧ (∀ u ∈ us, t ≤ u) := by
  induction ls with
  | nil =>
    refine ⟨us.foldr min 0,by simp,?_⟩
    clear h
    induction us with
    | nil => simp
    | cons u us ih =>
      intro b hb; rcases List.mem_cons.mp hb with rfl|hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih _ hb)
  | cons l ls ih =>
    obtain ⟨t,hl,hu⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨max l t,?_,?_⟩
    · intro b hb; rcases List.mem_cons.mp hb with rfl|hb
      · exact le_max_left _ _
      · exact (hl _ hb).trans (le_max_right _ _)
    · intro b hb; exact max_le (h _ List.mem_cons_self _ hb) (hu _ hb)

def Fits (rs : List (Row F n)) (x : Fin n → E) := ∀ r ∈ rs, 0 ≤ r.eval φ x

theorem projection (hφ : StrictMono φ) (rs : List (Row F (n+1))) (x : Fin n → E) :
    Fits φ (project rs) x ↔ ∃ t, Fits φ rs (Fin.cons t x) := by
  have low (r : Row F (n+1)) (h : 0 < r.a 0) (t : E) :
      0 ≤ r.eval φ (Fin.cons t x) ↔ r.bound.eval φ x ≤ t := by
    rw [eval_cons,eval_bound,div_le_iff₀ (by simpa using hφ h)]
    constructor <;> intro H <;> linarith
  have up (r : Row F (n+1)) (h : r.a 0 < 0) (t : E) :
      0 ≤ r.eval φ (Fin.cons t x) ↔ t ≤ r.bound.eval φ x := by
    rw [eval_cons,eval_bound,le_div_iff_of_neg (by simpa using hφ h)]
    constructor <;> intro H <;> linarith
  simp only [Fits,project,List.mem_append,List.mem_map,List.mem_filter,beq_iff_eq,
    List.mem_flatMap,decide_eq_true_eq,forall_exists_index,
    and_imp,or_imp,forall_and] 
  constructor
  · intro H
    have zero (r) (hr : r ∈ rs) (hz : r.a 0=0) : 0 ≤ r.tail.eval φ x := by
      exact H.1 _ _ hr hz rfl
    have cmp (l u) (hl : l ∈ rs) (hu : u ∈ rs) (pl : 0 < l.a 0) (nu : u.a 0 < 0) :
        l.bound.eval φ x ≤ u.bound.eval φ x := by
      have h := H.2 _ l hl pl u hu nu rfl
      rwa [eval_minus,sub_nonneg] at h
    let ls := (rs.filter fun r => 0 < r.a 0).map fun r => r.bound.eval φ x
    let us := (rs.filter fun r => r.a 0 < 0).map fun r => r.bound.eval φ x
    obtain ⟨t,ht,ht'⟩ := interval_fit ls us (by
      simp only [ls,us,List.mem_map,List.mem_filter,decide_eq_true_eq]
      rintro _ ⟨l,⟨hl,pl⟩,rfl⟩ _ ⟨u,⟨hu,nu⟩,rfl⟩; exact cmp _ _ hl hu pl nu)
    refine ⟨t,?_⟩
    intro r hr
    rcases lt_trichotomy (r.a 0) 0 with neg|eq|pos
    · apply (up _ neg _).mpr; apply ht'; simp [us]; exact ⟨r,⟨hr,neg⟩,rfl⟩
    · simpa [eval_cons,eq] using zero r hr eq
    · apply (low _ pos _).mpr; apply ht; simp [ls]; exact ⟨r,⟨hr,pos⟩,rfl⟩
  · rintro ⟨t,H⟩
    constructor
    · rintro _ r hr eq rfl; simpa [eval_cons,eq] using H r hr
    · rintro _ l hl pl u hu nu rfl
      rw [eval_minus,sub_nonneg]
      exact ((low _ pl _).mp (H _ hl)).trans ((up _ nu _).mp (H _ hu))

def feasible : (n : ℕ) → List (Row F n) → Bool
  | 0,rs => rs.all fun r => 0 ≤ r.c
  | n+1,rs => feasible n (project rs)

theorem feasible_spec (hφ : StrictMono φ) (rs : List (Row F n)) : feasible n rs = true ↔ ∃ x, Fits φ rs x := by
  induction n with
  | zero =>
    simp only [feasible,List.all_eq_true,decide_eq_true_eq,Fits,Row.eval,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,show ∀ a : F, (0:E) ≤ φ a ↔ 0 ≤ a from fun a => by simpa using (hφ.le_iff_le (a:=0) (b:=a))]
    exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [feasible,ih]
    constructor
    · rintro ⟨x,h⟩; obtain ⟨t,ht⟩ := (projection φ hφ rs x).mp h; exact ⟨_,ht⟩
    · rintro ⟨x,h⟩
      exact ⟨Fin.tail x,(projection φ hφ rs _).mpr ⟨x 0,by simpa using h⟩⟩

abbrev Normal (F : Type*) (n : ℕ) := Fin n → F
abbrev Cone (F : Type*) (n : ℕ) := List (Normal F n)
def dot (a : Normal F n) (x : Fin n → E) := ∑ i, φ (a i)*x i
def Inside (c : Cone F n) (x : Fin n → E) := ∀ a ∈ c, 0 ≤ dot φ a x
def support (fan : List (Cone F n)) : Set (Fin n → E) := {x | ∃ c ∈ fan, Inside φ c x}

theorem dot_scale (a : Normal F n) (s : E) (x : Fin n → E) :
    dot φ a (s • x)=s*dot φ a x := by simp [dot,mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm]
theorem dot_add (a : Normal F n) (x y : Fin n → E) :
    dot φ a (x+y)=dot φ a x+dot φ a y := by simp [dot,mul_add,sum_add_distrib]
theorem inside_scale {c : Cone F n} {x : Fin n → E} (hx : Inside φ c x) {s : E} (hs : 0 ≤ s) :
    Inside φ c (s • x) := fun a ha => by rw [dot_scale]; exact mul_nonneg hs (hx _ ha)

def choices : List (List α) → List (List α)
  | [] => [[]]
  | c::cs => c.flatMap fun a => (choices cs).map (a::·)

theorem choices_spec (cs : List (List α)) (P : α → Prop) :
    (∃ w ∈ choices cs, ∀ a ∈ w, P a) ↔ ∀ c ∈ cs, ∃ a ∈ c, P a := by
  induction cs with
  | nil => simp [choices]
  | cons c cs ih =>
    constructor
    · rintro ⟨w,hw,H⟩
      obtain ⟨a,ha,rest,hr,rfl⟩ : ∃ a ∈ c, ∃ rest ∈ choices cs, a::rest=w := by
        simpa [choices,List.mem_flatMap] using hw
      have H' := ih.mp ⟨rest,hr,fun b hb => H _ (List.mem_cons_of_mem _ hb)⟩
      intro c' hc; rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨_,ha,H _ List.mem_cons_self⟩
      · exact H' _ hc
    · intro H
      obtain ⟨a,ha,hp⟩ := H c List.mem_cons_self
      obtain ⟨rest,hr,hrest⟩ := ih.mpr (fun b hb => H _ (List.mem_cons_of_mem _ hb))
      exact ⟨a::rest,by simp [choices,List.mem_flatMap]; exact ⟨ha,hr⟩,
        fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ hp) (hrest b)⟩

theorem scale_negative (w : List α) (f : α → E) (h : ∀ a ∈ w, f a < 0) :
    ∃ s : E, 0 ≤ s ∧ ∀ a ∈ w, s*f a ≤ -1 := by
  induction w with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a w ih =>
    have ha := h _ List.mem_cons_self
    obtain ⟨t,ht,H⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    refine ⟨max t (-1/f a),ht.trans (le_max_left _ _),?_⟩
    intro b hb; rcases List.mem_cons.mp hb with rfl|hb
    · exact (div_le_iff_of_neg ha).mp (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right (le_max_left _ _) (h b (List.mem_cons_of_mem _ hb)).le).trans (H _ hb)

theorem append_addNat (x y : Fin n → α) (i : Fin n) :
    Fin.append x y (i.addNat n) = y i := by
  have he : i.addNat n = Fin.natAdd n i := Fin.ext (Nat.add_comm _ _)
  rw [he,Fin.append_right]

def leftRow (a : Normal F n) : Row F (n+n) := ⟨0,Fin.append a 0⟩
def rightRow (a : Normal F n) : Row F (n+n) := ⟨0,Fin.append 0 a⟩
def badRow (a : Normal F n) : Row F (n+n) := ⟨-1,Fin.append (-a) (-a)⟩

theorem left_eval (a : Normal F n) (x y : Fin n → E) :
    (leftRow a).eval φ (Fin.append x y)=dot φ a x := by
  simp [leftRow,Row.eval,Fin.sum_univ_add,append_addNat,dot]
theorem right_eval (a : Normal F n) (x y : Fin n → E) :
    (rightRow a).eval φ (Fin.append x y)=dot φ a y := by
  simp [rightRow,Row.eval,Fin.sum_univ_add,append_addNat,dot]
theorem bad_eval (a : Normal F n) (x y : Fin n → E) :
    (badRow a).eval φ (Fin.append x y) = -1-dot φ a (x+y) := by
  simp [badRow,Row.eval,Fin.sum_univ_add,append_addNat,dot,mul_add,sum_add_distrib,Pi.neg_apply,neg_mul]; ring

def system (c d w : Cone F n) := c.map leftRow ++ d.map rightRow ++ w.map badRow

theorem system_fits (c d w : Cone F n) (x y : Fin n → E) :
    Fits φ (system c d w) (Fin.append x y) ↔
      Inside φ c x ∧ Inside φ d y ∧ ∀ a ∈ w, dot φ a (x+y) ≤ -1 := by
  simp [Fits,system,Inside,List.mem_append,List.mem_map,or_imp,forall_and,
    left_eval,right_eval,bad_eval,sub_nonneg]

def convexSupport (fan : List (Cone F n)) : Bool :=
  !(fan.any fun c => fan.any fun d =>
    (choices fan).any fun w => feasible (n+n) (system c d w))

theorem convexSupport_spec (hφ : StrictMono φ) (fan : List (Cone F n)) :
    convexSupport fan = true ↔ Convex E (support φ fan) := by
  have scl (s : E) (hs : 0 ≤ s) (x) (hx : x ∈ support φ fan) : s • x ∈ support φ fan := by
    obtain ⟨c,hc,hi⟩ := hx; exact ⟨c,hc,inside_scale φ hi hs⟩
  have add_iff : Convex E (support φ fan) ↔
      ∀ x ∈ support φ fan, ∀ y ∈ support φ fan, x+y ∈ support φ fan := by
    constructor
    · intro h x hx y hy
      have mid := h hx hy (a:=(1/2:E)) (b:=(1/2:E)) (by norm_num) (by norm_num) (by norm_num)
      simpa [smul_add,smul_smul] using scl 2 (by norm_num) _ mid
    · intro h x hx y hy a b ha hb _; exact h _ (scl _ ha _ hx) _ (scl _ hb _ hy)
  rw [add_iff]
  have exists_bad : (fan.any fun c => fan.any fun d =>
      (choices fan).any fun w => feasible (n+n) (system c d w)) = true ↔
      ∃ x ∈ support φ fan, ∃ y ∈ support φ fan, x+y ∉ support φ fan := by
    simp only [List.any_eq_true,feasible_spec φ hφ]
    constructor
    · rintro ⟨c,hc,d,hd,w,hw,z,hz⟩
      let x i := z (Fin.castAdd n i)
      let y i := z (Fin.natAdd n i)
      have he : Fin.append x y=z := Fin.append_castAdd_natAdd
      rw [← he] at hz
      obtain ⟨hx,hy,H⟩ := (system_fits φ c d w x y).mp hz
      refine ⟨x,⟨c,hc,hx⟩,y,⟨d,hd,hy⟩,?_⟩
      rintro ⟨b,hb,hi⟩
      obtain ⟨a,ha,H'⟩ := (choices_spec _ _).mp ⟨w,hw,H⟩ b hb
      linarith [hi a ha]
    · rintro ⟨x,⟨c,hc,hx⟩,y,⟨d,hd,hy⟩,out⟩
      have fail (b) (hb : b ∈ fan) : ∃ a ∈ b, dot φ a (x+y)<0 := by
        by_contra! H; exact out ⟨b,hb,H⟩
      obtain ⟨w,hw,H⟩ := (choices_spec fan _).mpr fail
      obtain ⟨s,hs,scale⟩ := scale_negative w _ H
      refine ⟨c,hc,d,hd,w,hw,Fin.append (s • x) (s • y),(system_fits φ _ _ _ _ _).mpr
        ⟨inside_scale φ hx hs,inside_scale φ hy hs,?_⟩⟩
      intro a ha; rw [← smul_add,dot_scale]; exact scale _ ha
  unfold convexSupport
  rw [Bool.not_eq_true', ← Bool.not_eq_true,exists_bad]
  push Not
  rfl

theorem rational_real_equivalence (fan : List (Cone ℚ n)) :
    Convex ℝ (support (Rat.castHom ℝ) fan) ↔ Convex ℚ (support (RingHom.id ℚ) fan) := by
  rw [← convexSupport_spec (Rat.castHom ℝ) (by intro x y h; change (x:ℝ) < (y:ℝ); exact_mod_cast h),
    ← convexSupport_spec (RingHom.id ℚ) (fun _ _ h => h)]

/-- Two opposing closed half-planes fill the plane. Two perpendicular positive
half-planes leave an open quadrant out and do not have convex union. -/
theorem plane_examples :
    convexSupport (n:=2) ([ [![1,0]], [![-1,0]] ] : List (Cone ℚ 2)) = true ∧
    convexSupport (n:=2) ([ [![1,0]], [![0,1]] ] : List (Cone ℚ 2)) = false := by
  decide +kernel
end SupportTest

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S scale
  constructor
  · intro h x hx y hy
    have mid := h hx hy (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have res := scale 2 (by norm_num) _ mid
    simpa [smul_add,smul_smul] using res
  · intro h x hx y hy a b ha hb _
    exact h _ (scale _ ha _ hx) _ (scale _ hb _ hy)
