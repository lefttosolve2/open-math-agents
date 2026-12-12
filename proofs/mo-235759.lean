import OMAStatements.S_mo_235759
import Mathlib

/-!
# A mirror-symmetric threading with one bend on each side

The upper rope goes from the positive x end to the positive y end via
(-p,-q,h). The straight axis meets its triangular cap at height
h/(1+p+q). In projection the two crossings lie at heights
2h/(2+2p+q) and h/(1+2p+q), and the depths have opposite signs.
All lower-rope data follow by central inversion.
-/

namespace Axes
open OMA.S_mo_235759 Set
noncomputable section

lemma center {p q : V} (hp : properStraight p q) : (0:V) ∈ arc p q := by
  obtain ⟨a,b,h⟩ := hp
  have t := h (1/2) ⟨by norm_num,by norm_num⟩
  refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [interiorO,X,Y,Z,leg,smul_eq_mul] at t
  all_goals norm_num [X,Y,Z,leg,smul_eq_mul,Prod.ext_iff]

lemma flip (R : Set V) (x : V) : x ∈ opposite R ↔ -x ∈ R := by
  constructor
  · rintro ⟨v,e,rfl⟩;simpa using e
  · intro h;exact ⟨_,h,neg_neg x⟩

lemma flip_core {x : V} (h : x ∈ core) : -x ∈ core := by
  obtain ⟨t,⟨a,b⟩,rfl⟩ := h
  exact ⟨-t,⟨by linarith,by linarith⟩,by simp [Z]⟩

lemma invariant (R : Set V) :
    opposite (R ∪ opposite R ∪ core) = R ∪ opposite R ∪ core := by
  ext x
  have e : -x ∈ core ↔ x ∈ core := ⟨fun h => by simpa using flip_core h,flip_core⟩
  simp only [flip,mem_union,neg_neg,e]
  tauto

def bend (p q h : ℝ) : V := (-p,-q,h)

lemma left (p q h t : ℝ) :
    leg X (bend p q h) t = (1-t-t*p,-t*q,t*h) := by
  simp [leg,X,bend,smul_eq_mul,sub_eq_add_neg]
lemma right (p q h t : ℝ) :
    leg Y (bend p q h) t = (-t*p,1-t-t*q,t*h) := by
  simp [leg,Y,bend,smul_eq_mul,sub_eq_add_neg]

lemma ending (b : V) (e : V) : leg e b 1 = b := by simp [leg]

variable {p q h : ℝ}

lemma lands (a : 0<p) (b : 0<q) (c : 0<h) (d : p+q+h<1) :
    ∀ e ∈ ({X,Y}:Set V), Function.Injective (leg e (bend p q h)) ∧
    ∀ t ∈ Ioc (0:ℝ) 1, interiorO (leg e (bend p q h) t) := by
  intro e he
  constructor
  · intro r t l
    rcases he with rfl|he
    · rw [left,left] at l
      exact mul_right_cancel₀ c.ne' (congrArg (fun v : V => v.2.2) l)
    · rw [show e=Y from he,right,right] at l
      exact mul_right_cancel₀ c.ne' (congrArg (fun v : V => v.2.2) l)
  rintro t ⟨lo,hi⟩
  have tp := mul_pos lo a
  have tq := mul_pos lo b
  have th := mul_pos lo c
  have z := mul_lt_mul_of_pos_left d lo
  rcases he with rfl|he
  · rw [left]
    change |1-t-t*p|+|-t*q|+|t*h| < 1
    rw [neg_mul,abs_neg,abs_of_pos tq,abs_of_pos th]
    rcases le_total 0 (1-t-t*p) with g|g
    · rw [abs_of_nonneg g];linarith
    · rw [abs_of_nonpos g];linarith
  · rw [show e=Y from he,right]
    change |-t*p|+|1-t-t*q|+|t*h| < 1
    rw [neg_mul,abs_neg,abs_of_pos tp,abs_of_pos th]
    rcases le_total 0 (1-t-t*q) with g|g
    · rw [abs_of_nonneg g];linarith
    · rw [abs_of_nonpos g];linarith

end
end Axes

namespace Axes
open OMA.S_mo_235759 Set
noncomputable section

variable {p q h : ℝ}

lemma projected (p q h t : ℝ) :
    screen (leg X (bend p q h) t) = (2-(2+2*p+q)*t,t*h) ∧
    screen (leg Y (bend p q h) t) = (1-(1+2*p+q)*t,t*h) := by
  rw [left,right]
  simp only [screen,Prod.mk.injEq]
  simp;constructor <;> ring

lemma inter {t u : ℝ} (c : 0<h)
    (e : screen (leg X (bend p q h) t) = screen (leg Y (bend p q h) u)) :
    t = 1 ∧ u = 1 := by
  rw [(projected ..).1,(projected ..).2,Prod.mk.injEq] at e
  have a := mul_right_cancel₀ c.ne' e.2
  subst u
  constructor <;> linarith [e.1]

lemma meets (p q : ℝ) (c : 0<h) :
    arc X (bend p q h) ∩ arc Y (bend p q h) = {bend p q h} := by
  ext z
  constructor
  · rintro ⟨⟨t,_,rfl⟩,⟨u,_,e⟩⟩
    obtain ⟨rfl,_⟩ := inter c (congrArg screen e.symm)
    exact ending _ _
  · rintro rfl
    exact ⟨⟨1,right_mem_Icc.mpr zero_le_one,ending _ _⟩,
      ⟨1,right_mem_Icc.mpr zero_le_one,ending _ _⟩⟩

lemma front (p q : ℝ) (c : 0<h) :
    InjOn screen (rope (bend p q h)) := by
  intro x hx y hy e
  rcases hx with ⟨t,_,rfl⟩|⟨t,_,rfl⟩ <;> rcases hy with ⟨u,_,rfl⟩|⟨u,_,rfl⟩
  · rw [(projected ..).1,(projected ..).1,Prod.mk.injEq] at e
    rw [mul_right_cancel₀ c.ne' e.2]
  · obtain ⟨rfl,rfl⟩ := inter c e
    rw [ending,ending]
  · obtain ⟨rfl,rfl⟩ := inter c e.symm
    rw [ending,ending]
  · rw [(projected ..).2,(projected ..).2,Prod.mk.injEq] at e
    rw [mul_right_cancel₀ c.ne' e.2]

lemma half (p q : ℝ) (c : 0<h) (x : V) (hx : x ∈ rope (bend p q h)) :
    0 < (screen x).2 ∨ ((screen x).2 = 0 ∧ 0 < (screen x).1) := by
  rcases hx with ⟨t,⟨l,_⟩,rfl⟩|⟨t,⟨l,_⟩,rfl⟩
  · rw [(projected ..).1]
    rcases l.eq_or_lt with rfl|lt
    · right;norm_num
    · exact Or.inl (mul_pos lt c)
  · rw [(projected ..).2]
    rcases l.eq_or_lt with rfl|lt
    · right;norm_num
    · exact Or.inl (mul_pos lt c)

lemma apart (p q : ℝ) (c : 0<h) :
    Disjoint (screen '' rope (bend p q h)) (screen '' opposite (rope (bend p q h))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨_,⟨y,hy,rfl⟩,e⟩
  have a := half p q c x hx
  have b := half p q c y hy
  simp only [screen,Prod.fst_neg,Prod.snd_neg,Prod.mk.injEq] at a b e
  rcases a with a|a <;> rcases b with b|b <;> linarith

lemma pierce (a : 0<p) (b : 0<q) (c : 0<h) (d : p+q+h<1) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ r, pierces (bend p q h) r ↔ r=t := by
  have nn : 0 < 1+p+q := by positivity
  refine ⟨h/(1+p+q),⟨by positivity,(div_lt_one nn).mpr (by linarith)⟩,?_⟩
  intro r
  constructor
  · rintro ⟨u,v,w,_,_,_,s,e⟩
    simp [X,Y,bend,Z,smul_eq_mul] at e
    apply (eq_div_iff nn.ne').mpr
    obtain ⟨j,k,rfl⟩ := e
    linear_combination h * s - h * j - h * k
  · rintro rfl
    refine ⟨p/(1+p+q),q/(1+p+q),1/(1+p+q),by positivity,by positivity,by positivity,?_,?_⟩
    · field_simp;ring
    · simp [X,Y,bend,Z,smul_eq_mul,div_eq_mul_inv]
      constructor
      · ring
      · constructor <;> ring

end
end Axes

namespace Axes
open OMA.S_mo_235759 Set
noncomputable section
variable {p q h : ℝ}

lemma sight (a : 0<p) (b : 0<q) (c : 0<h) (d : p+q+h<1) :
    ∃ u v : ℝ, 0 < v ∧ v < u ∧ u < 1 ∧
      (∀ t, crossing X (bend p q h) t ↔ t=u) ∧
      (∀ t, crossing Y (bend p q h) t ↔ t=v) ∧
      (∀ x ∈ arc X (bend p q h), screen x = screen (Z u) → 0 < depth x) ∧
      (∀ x ∈ arc Y (bend p q h), screen x = screen (Z v) → depth x < 0) := by
  let r : ℝ := 2/(2+2*p+q)
  let s : ℝ := 1/(1+2*p+q)
  have pr : 0 < r := by unfold r;positivity
  have ps : 0 < s := by unfold s;positivity
  have rs : s < r := by
    unfold s r; rw [div_lt_div_iff₀ (by positivity) (by positivity)];linarith
  have rt : r < 1 := (div_lt_one (by positivity : 0 < 2+2*p+q)).mpr (by linarith)
  have ex : (2+2*p+q)*r = 2 := mul_div_cancel₀ _ (by positivity)
  have ey : (1+2*p+q)*s = 1 := mul_div_cancel₀ _ (by positivity)
  have x (t w : ℝ) : screen (leg X (bend p q h) w) = screen (Z t) ↔ w=r ∧ t=w*h := by
    rw [(projected ..).1]
    norm_num [screen,Z]
    constructor
    · rintro ⟨e,f⟩
      exact ⟨mul_left_cancel₀ (by positivity : (2+2*p+q)≠0) (by linarith only [e,ex]), f.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨by linarith only [ex],rfl⟩
  have y (t w : ℝ) : screen (leg Y (bend p q h) w) = screen (Z t) ↔ w=s ∧ t=w*h := by
    rw [(projected ..).2]
    norm_num [screen,Z]
    constructor
    · rintro ⟨e,f⟩
      exact ⟨mul_left_cancel₀ (by positivity : (1+2*p+q)≠0) (by linarith only [e,ey]), f.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨by linarith only [ey],rfl⟩
  refine ⟨r*h,s*h,mul_pos ps c,mul_lt_mul_of_pos_right rs c,
    (mul_lt_of_lt_one_left c rt).trans (by linarith),?_,?_,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨_,⟨w,_,rfl⟩,e⟩
      obtain ⟨eq,j⟩ := (x t w).mp e
      rw [j,eq]
    · rintro rfl
      exact ⟨_,⟨r,⟨pr.le,rt.le⟩,rfl⟩,(x _ _).mpr ⟨rfl,rfl⟩⟩
  · intro t
    constructor
    · rintro ⟨_,⟨w,_,rfl⟩,e⟩
      obtain ⟨eq,j⟩ := (y t w).mp e
      rw [j,eq]
    · rintro rfl
      exact ⟨_,⟨s,⟨ps.le,rs.le.trans rt.le⟩,rfl⟩,(y _ _).mpr ⟨rfl,rfl⟩⟩
  · rintro _ ⟨w,_,rfl⟩ e
    rw [((x _ _).mp e).1,left]
    simp only [depth]
    linarith only [ex,mul_pos pr b]
  · rintro _ ⟨w,_,rfl⟩ e
    rw [((y _ _).mp e).1,right]
    simp only [depth]
    linarith only [ey,mul_pos ps a]

lemma family (a : 0<p) (b : 0<q) (c : 0<h) (d : p+q+h<1) :
    tangle (bend p q h) := by
  have proj := apart p q c
  have g := sight a b c d
  have free : Disjoint (rope (bend p q h)) core := by
    obtain ⟨u,v,_,_,_,x,y,l,r⟩ := g
    rw [Set.disjoint_left]
    rintro _ hx ⟨t,_,rfl⟩
    rcases hx with h|h
    · obtain rfl := (x t).mp ⟨_,h,rfl⟩
      have := l _ h rfl
      norm_num [depth,Z] at this
    · obtain rfl := (y t).mp ⟨_,h,rfl⟩
      have := r _ h rfl
      norm_num [depth,Z] at this
  refine ⟨lands a b c d,meets p q c,?_,free,?_,invariant _,?_,pierce a b c d,front p q c,proj,g⟩
  · exact Set.disjoint_left.mpr fun _ x y =>
      Set.disjoint_left.mp proj (Set.mem_image_of_mem screen x) (Set.mem_image_of_mem screen y)
  · exact Set.disjoint_left.mpr fun z x y => Set.disjoint_left.mp free ((flip _ z).mp x) (flip_core y)
  · simp only [transverse,X,Y,bend]; nlinarith

end
end Axes

theorem OMA.solution : type_of% @OMA.S_mo_235759.main := by
  exact ⟨fun _ _ _ a b c d => Axes.family a b c d,
    fun _ _ _ _ x y => ⟨Axes.center x,Axes.center y⟩,fun _ => rfl⟩
