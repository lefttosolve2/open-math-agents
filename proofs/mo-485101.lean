import OMAStatements.S_mo_485101
import Mathlib

-- Problem: mo-485101
-- Upstream: https://mathoverflow.net/questions/485101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_485101

open OMA.S_mo_485101
universe u

structure V (t : ℚ) : Type u where
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ

theorem veq {t : ℚ} {x y : V.{u} t}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (he : x.e = y.e) : x = y := by
  cases x
  cases y
  congr

instance (t : ℚ) : Zero (V.{u} t) := ⟨⟨0,0,0,0⟩⟩
instance (t : ℚ) : One (V.{u} t) := ⟨⟨1,0,0,0⟩⟩
instance (t : ℚ) : Add (V.{u} t) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩⟩
instance (t : ℚ) : Neg (V.{u} t) := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.e⟩⟩
instance (t : ℚ) : Mul (V.{u} t) := ⟨fun x y => ⟨x.a*y.a, x.a*y.b+x.b*y.a,
    x.a*y.c+x.c*y.a, x.a*y.e+x.e*y.a+t*x.b*y.b⟩⟩

theorem za {t : ℚ} : (0 : V.{u} t).a = 0 := rfl
theorem zb {t : ℚ} : (0 : V.{u} t).b = 0 := rfl
theorem zc {t : ℚ} : (0 : V.{u} t).c = 0 := rfl
theorem ze {t : ℚ} : (0 : V.{u} t).e = 0 := rfl
theorem oa {t : ℚ} : (1 : V.{u} t).a = 1 := rfl
theorem ob {t : ℚ} : (1 : V.{u} t).b = 0 := rfl
theorem oc {t : ℚ} : (1 : V.{u} t).c = 0 := rfl
theorem oe {t : ℚ} : (1 : V.{u} t).e = 0 := rfl
theorem aa {t : ℚ} (x y : V.{u} t) : (x+y).a = x.a+y.a := rfl
theorem ab {t : ℚ} (x y : V.{u} t) : (x+y).b = x.b+y.b := rfl
theorem ac {t : ℚ} (x y : V.{u} t) : (x+y).c = x.c+y.c := rfl
theorem ae {t : ℚ} (x y : V.{u} t) : (x+y).e = x.e+y.e := rfl
theorem na {t : ℚ} (x : V.{u} t) : (-x).a = -x.a := rfl
theorem nb {t : ℚ} (x : V.{u} t) : (-x).b = -x.b := rfl
theorem nc {t : ℚ} (x : V.{u} t) : (-x).c = -x.c := rfl
theorem ne' {t : ℚ} (x : V.{u} t) : (-x).e = -x.e := rfl
theorem ma {t : ℚ} (x y : V.{u} t) : (x*y).a = x.a*y.a := rfl
theorem mb {t : ℚ} (x y : V.{u} t) : (x*y).b = x.a*y.b+x.b*y.a := rfl
theorem mc {t : ℚ} (x y : V.{u} t) : (x*y).c = x.a*y.c+x.c*y.a := rfl
theorem me {t : ℚ} (x y : V.{u} t) : (x*y).e = x.a*y.e+x.e*y.a+t*x.b*y.b := rfl

instance (t : ℚ) : CommRing (V.{u} t) :=
  CommRing.ofMinimalAxioms
    (by intros; apply veq <;> simp only [aa,ab,ac,ae] <;> ring)
    (by intros; apply veq <;> simp only [aa,ab,ac,ae,za,zb,zc,ze] <;> ring)
    (by intros; apply veq <;> simp only [aa,ab,ac,ae,na,nb,nc,ne',za,zb,zc,ze] <;> ring)
    (by intros; apply veq <;> simp only [ma,mb,mc,me] <;> ring)
    (by intros; apply veq <;> simp only [ma,mb,mc,me] <;> ring)
    (by intros; apply veq <;> simp only [ma,mb,mc,me,oa,ob,oc,oe] <;> ring)
    (by intros; apply veq <;> simp only [ma,mb,mc,me,aa,ab,ac,ae] <;> ring)

instance (t : ℚ) : SMul ℚ (V.{u} t) := ⟨fun r x => ⟨r*x.a,r*x.b,r*x.c,r*x.e⟩⟩

theorem sa {t : ℚ} (r : ℚ) (x : V.{u} t) : (r • x).a = r*x.a := rfl
theorem sb {t : ℚ} (r : ℚ) (x : V.{u} t) : (r • x).b = r*x.b := rfl
theorem sc {t : ℚ} (r : ℚ) (x : V.{u} t) : (r • x).c = r*x.c := rfl
theorem se {t : ℚ} (r : ℚ) (x : V.{u} t) : (r • x).e = r*x.e := rfl

instance (t : ℚ) : Module ℚ (V.{u} t) where
  one_smul := by intros; apply veq <;> simp only [sa,sb,sc,se] <;> ring
  mul_smul := by intros; apply veq <;> simp only [sa,sb,sc,se] <;> ring
  smul_zero := by intros; apply veq <;> simp only [sa,sb,sc,se,za,zb,zc,ze] <;> ring
  smul_add := by intros; apply veq <;> simp only [sa,sb,sc,se,aa,ab,ac,ae] <;> ring
  add_smul := by intros; apply veq <;> simp only [sa,sb,sc,se,aa,ab,ac,ae] <;> ring
  zero_smul := by intros; apply veq <;> simp only [sa,sb,sc,se,za,zb,zc,ze] <;> ring

instance (t : ℚ) : Algebra ℚ (V.{u} t) :=
  Algebra.ofModule
    (by intros; apply veq <;> simp only [sa,sb,sc,se,ma,mb,mc,me] <;> ring)
    (by intros; apply veq <;> simp only [sa,sb,sc,se,ma,mb,mc,me] <;> ring)

theorem suba {t : ℚ} (x y : V.{u} t) : (x-y).a = x.a-y.a := by
  rw [sub_eq_add_neg,aa,na,sub_eq_add_neg]
theorem subb {t : ℚ} (x y : V.{u} t) : (x-y).b = x.b-y.b := by
  rw [sub_eq_add_neg,ab,nb,sub_eq_add_neg]
theorem subc {t : ℚ} (x y : V.{u} t) : (x-y).c = x.c-y.c := by
  rw [sub_eq_add_neg,ac,nc,sub_eq_add_neg]
theorem sube {t : ℚ} (x y : V.{u} t) : (x-y).e = x.e-y.e := by
  rw [sub_eq_add_neg,ae,ne',sub_eq_add_neg]

def gr (t : ℚ) (i : ℕ) : Submodule ℚ (V.{u} t) where
  carrier := {x | (i ≠ 0 → x.a = 0) ∧ (i ≠ 2 → x.b = 0) ∧
    (i ≠ 3 → x.c = 0) ∧ (i ≠ 4 → x.e = 0)}
  zero_mem' := by simp [za,zb,zc,ze]
  add_mem' := by
    intro x y hx hy
    change (_ ∧ _ ∧ _ ∧ _) at hx hy ⊢
    exact ⟨fun h => by rw [aa,hx.1 h,hy.1 h,add_zero],
      fun h => by rw [ab,hx.2.1 h,hy.2.1 h,add_zero],
      fun h => by rw [ac,hx.2.2.1 h,hy.2.2.1 h,add_zero],
      fun h => by rw [ae,hx.2.2.2 h,hy.2.2.2 h,add_zero]⟩
  smul_mem' := by
    intro r x hx
    change (_ ∧ _ ∧ _ ∧ _) at hx ⊢
    exact ⟨fun h => by rw [sa,hx.1 h,mul_zero],
      fun h => by rw [sb,hx.2.1 h,mul_zero],
      fun h => by rw [sc,hx.2.2.1 h,mul_zero],
      fun h => by rw [se,hx.2.2.2 h,mul_zero]⟩

theorem memgr {t : ℚ} {i : ℕ} {x : V.{u} t} : x ∈ gr t i ↔
    (i ≠ 0 → x.a = 0) ∧ (i ≠ 2 → x.b = 0) ∧
    (i ≠ 3 → x.c = 0) ∧ (i ≠ 4 → x.e = 0) := Iff.rfl

def la (t : ℚ) : V.{u} t →ₗ[ℚ] ℚ where
  toFun := V.a
  map_add' := aa
  map_smul' := sa
def lb (t : ℚ) : V.{u} t →ₗ[ℚ] ℚ where
  toFun := V.b
  map_add' := ab
  map_smul' := sb
def lc (t : ℚ) : V.{u} t →ₗ[ℚ] ℚ where
  toFun := V.c
  map_add' := ac
  map_smul' := sc
def le (t : ℚ) : V.{u} t →ₗ[ℚ] ℚ where
  toFun := V.e
  map_add' := ae
  map_smul' := se

theorem gr_internal (t : ℚ) : DirectSum.IsInternal (gr.{u} t) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hy
    rw [memgr] at hx
    apply veq
    · rw [za]
      by_cases hi : i = 0
      · have hle : (⨆ (j) (_ : j ≠ i), gr t j) ≤ (la t).ker := by
          refine iSup_le fun j => iSup_le fun hj y hy => ?_
          exact (memgr.mp hy).1 (by omega)
        exact hle hy
      · exact hx.1 hi
    · rw [zb]
      by_cases hi : i = 2
      · have hle : (⨆ (j) (_ : j ≠ i), gr t j) ≤ (lb t).ker := by
          refine iSup_le fun j => iSup_le fun hj y hy => ?_
          exact (memgr.mp hy).2.1 (by omega)
        exact hle hy
      · exact hx.2.1 hi
    · rw [zc]
      by_cases hi : i = 3
      · have hle : (⨆ (j) (_ : j ≠ i), gr t j) ≤ (lc t).ker := by
          refine iSup_le fun j => iSup_le fun hj y hy => ?_
          exact (memgr.mp hy).2.2.1 (by omega)
        exact hle hy
      · exact hx.2.2.1 hi
    · rw [ze]
      by_cases hi : i = 4
      · have hle : (⨆ (j) (_ : j ≠ i), gr t j) ≤ (le t).ker := by
          refine iSup_le fun j => iSup_le fun hj y hy => ?_
          exact (memgr.mp hy).2.2.2 (by omega)
        exact hle hy
      · exact hx.2.2.2 hi
  · apply top_unique
    intro x _
    have ha : (⟨x.a,0,0,0⟩ : V t) ∈ gr t 0 := by simp [memgr]
    have hb : (⟨0,x.b,0,0⟩ : V t) ∈ gr t 2 := by simp [memgr]
    have hc : (⟨0,0,x.c,0⟩ : V t) ∈ gr t 3 := by simp [memgr]
    have he : (⟨0,0,0,x.e⟩ : V t) ∈ gr t 4 := by simp [memgr]
    have hh := Submodule.add_mem (⨆ i, gr t i)
      (Submodule.add_mem _ (Submodule.add_mem _ (le_iSup (gr t) 0 ha) (le_iSup (gr t) 2 hb))
        (le_iSup (gr t) 3 hc)) (le_iSup (gr t) 4 he)
    convert hh using 1
    apply veq <;> simp [aa,ab,ac,ae]


theorem gr_mul {t : ℚ} {i j : ℕ} {x y : V.{u} t}
    (hx : x ∈ gr t i) (hy : y ∈ gr t j) : x*y ∈ gr t (i+j) := by
  rw [memgr] at hx hy ⊢
  have kill (a b : ℚ) (m n : ℕ) (ha : i ≠ m → a = 0) (hb : j ≠ n → b = 0)
      (h : i+j ≠ m+n) : a*b = 0 := by
    by_cases hi : i = m
    · rw [hb (by omega),mul_zero]
    · rw [ha hi,zero_mul]
  refine ⟨fun h => ?_, fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [ma,kill _ _ 0 0 hx.1 hy.1 (by omega)]
  · rw [mb,kill _ _ 0 2 hx.1 hy.2.1 (by omega),
      kill _ _ 2 0 hx.2.1 hy.1 (by omega),add_zero]
  · rw [mc,kill _ _ 0 3 hx.1 hy.2.2.1 (by omega),
      kill _ _ 3 0 hx.2.2.1 hy.1 (by omega),add_zero]
  · rw [me,kill _ _ 0 4 hx.1 hy.2.2.2 (by omega),
      kill _ _ 4 0 hx.2.2.2 hy.1 (by omega),
      mul_assoc, kill _ _ 2 2 hx.2.1 hy.2.1 (by omega),mul_zero,add_zero,add_zero]

theorem gr_comm {t : ℚ} {i j : ℕ} {x y : V.{u} t}
    (hx : x ∈ gr t i) (hy : y ∈ gr t j) : x*y = (-1 : ℚ)^(i*j) • (y*x) := by
  rw [memgr] at hx hy
  by_cases hi : i = 0
  · simp [hi,mul_comm]
  by_cases hj : j = 0
  · simp [hj,mul_comm]
  by_cases hi' : i = 2
  · rw [hi', pow_mul]
    norm_num [mul_comm]
  by_cases hj' : j = 2
  · rw [hj', Nat.mul_comm, pow_mul]
    norm_num [mul_comm]
  have hxy : x*y = 0 := by
    apply veq <;> simp [ma,mb,mc,me,za,zb,zc,ze,hx.1 hi,hy.1 hj,hx.2.1 hi']
  rw [mul_comm y x, hxy, smul_zero]

def dv (t : ℚ) : V.{u} t →ₗ[ℚ] V.{u} t where
  toFun x := ⟨0,0,0,x.c⟩
  map_add' := by intros; apply veq <;> simp [aa,ab,ac,ae]
  map_smul' := by intros; apply veq <;> simp [sa,sb,sc,se]

theorem da {t : ℚ} (x : V.{u} t) : (dv t x).a = 0 := rfl
theorem db {t : ℚ} (x : V.{u} t) : (dv t x).b = 0 := rfl
theorem dc {t : ℚ} (x : V.{u} t) : (dv t x).c = 0 := rfl
theorem de {t : ℚ} (x : V.{u} t) : (dv t x).e = x.c := rfl

theorem gr_d {t : ℚ} {i : ℕ} {x : V.{u} t} (hx : x ∈ gr t i) : dv t x ∈ gr t (i+1) := by
  rw [memgr] at hx ⊢
  exact ⟨fun _ => da x,fun _ => db x,fun _ => dc x,fun h => hx.2.2.1 (by omega)⟩

theorem dv_sq {t : ℚ} (x : V.{u} t) : dv t (dv t x) = 0 := by
  apply veq <;> simp [da,db,dc,de,za,zb,zc,ze]

theorem dv_rule {t : ℚ} {i : ℕ} {x : V.{u} t} (hx : x ∈ gr t i) (y : V.{u} t) :
    dv t (x*y) = dv t x*y + (-1 : ℚ)^i • (x*dv t y) := by
  rw [memgr] at hx
  apply veq
  · simp [da,aa,sa,ma]
  · simp [db,da,ab,sb,mb]
  · simp [dc,da,ac,sc,mc]
  · simp only [de,ae,se,me,da,db,mc,zero_mul,mul_zero,zero_add,add_zero]
    by_cases hi : i = 0
    · simp [hi, add_comm]
    · simp [hx.1 hi]

abbrev alg (t : ℚ) : CDGA.{u} where
  carrier := V.{u} t
  ring := inferInstance
  algebra := inferInstance
  grade := gr t
  directSum := gr_internal t
  one_mem := by simp [memgr,oa,ob,oc,oe]
  mul_mem := gr_mul
  graded_comm := gr_comm
  d := dv t
  d_mem := gr_d
  d_sq := dv_sq
  leibniz := dv_rule

def proj : V.{u} 1 →ₐ[ℚ] V.{u} 0 where
  toFun x := ⟨x.a,x.b,0,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by intros; apply veq <;> simp [aa,ab,ac,ae]
  map_mul' := by intros; apply veq <;> simp [ma,mb,mc,me]
  commutes' r := by
    change (⟨(r • (1 : V.{u} 1)).a,(r • (1 : V.{u} 1)).b,0,0⟩ : V.{u} 0) =
      r • (1 : V.{u} 0)
    apply veq <;> simp [sa,sb,sc,se,oa,ob,oc,oe]

theorem pa (x : V.{u} 1) : (proj x).a = x.a := rfl
theorem pb (x : V.{u} 1) : (proj x).b = x.b := rfl
theorem pc (x : V.{u} 1) : (proj x).c = 0 := rfl
theorem pe (x : V.{u} 1) : (proj x).e = 0 := rfl

def mapF : Hom (alg.{u} 1) (alg.{u} 0) where
  alg := proj
  graded := by
    intro i x hx
    change x ∈ gr 1 i at hx
    change proj x ∈ gr 0 i
    rw [memgr] at hx ⊢
    exact ⟨hx.1,hx.2.1,fun _ => pc x,fun _ => pe x⟩
  comm_d := by
    intro x
    change proj (dv 1 x) = dv 0 (proj x)
    apply veq <;> simp [pa,pb,pc,pe,da,db,dc,de]

theorem closed_iff {t : ℚ} (x : V.{u} t) : (alg t).d x = 0 ↔ x.c = 0 := by
  change dv t x = 0 ↔ _
  constructor
  · intro h
    simpa only [de,ze] using congrArg V.e h
  · intro h
    apply veq <;> simp [da,db,dc,de,za,zb,zc,ze,h]

theorem bd_iff {t : ℚ} {n : ℕ} {x : V.{u} t} (hx : x ∈ gr t n) :
    IsBoundary (alg t) n x ↔ x.a = 0 ∧ x.b = 0 ∧ x.c = 0 := by
  constructor
  · intro h
    rcases h with h | ⟨m,y,hm,hy,he⟩
    · rw [h]; exact ⟨za,zb,zc⟩
    · change dv t y = x at he
      rw [← he]
      exact ⟨da y,db y,dc y⟩
  · rintro ⟨ha,hb,hc⟩
    by_cases he : x.e = 0
    · left
      exact veq ha hb hc he
    · right
      have hn : n = 4 := by
        by_contra h
        exact he ((memgr.mp hx).2.2.2 h)
      refine ⟨3,⟨0,0,x.e,0⟩,by omega,?_,?_⟩
      · change (⟨0,0,x.e,0⟩ : V.{u} t) ∈ gr t 3
        simp [memgr]
      · change dv t (⟨0,0,x.e,0⟩ : V.{u} t) = x
        exact veq ha.symm hb.symm hc.symm rfl

theorem map_quasi : QuasiIso mapF.{u} := by
  constructor
  · intro n x hx hd hb
    change x ∈ gr 1 n at hx
    have hxp : proj x ∈ gr 0 n := mapF.graded n x hx
    change IsBoundary (alg 0) n (proj x) at hb
    have he := (bd_iff hxp).mp hb
    exact (bd_iff hx).mpr ⟨he.1,he.2.1,(closed_iff x).mp hd⟩
  · intro n y hy hd
    change y ∈ gr 0 n at hy
    let x : V.{u} 1 := ⟨y.a,y.b,0,0⟩
    have hx : x ∈ gr 1 n := by
      exact ⟨(memgr.mp hy).1,(memgr.mp hy).2.1,fun _ => rfl,fun _ => rfl⟩
    refine ⟨x,hx,(closed_iff x).mpr rfl,?_⟩
    change IsBoundary (alg 0) n (y-proj x)
    have hp : proj x ∈ gr 0 n := mapF.graded n x hx
    apply (bd_iff (Submodule.sub_mem _ hy hp)).mpr
    simp [suba,subb,subc,pa,pb,pc,x,(closed_iff y).mp hd]


def ident (A : CDGA.{u}) : Hom A A where
  alg := AlgHom.id ℚ A.carrier
  graded := fun _ _ hx => hx
  comm_d := fun _ => rfl

theorem ident_sullivan (A : CDGA.{u}) : IsSullivanExtension (ident A) := by
  refine ⟨PEmpty.{u+1},fun _ _ => False,fun _ => 0,fun j => PEmpty.elim j,?_,?_,?_,?_⟩
  · constructor
  · intro j
    exact PEmpty.elim j
  · intro j
    exact PEmpty.elim j
  · intro C g w hg _
    refine ⟨g,⟨hg,?_,fun j => PEmpty.elim j⟩,?_⟩
    · ext x
      rfl
    · intro h hh
      have he := hh.2.1
      simpa [ident] using he

theorem model_ret : HasModelRetraction mapF.{u} := by
  refine ⟨alg 1, ident _, mapF, ident _, ident_sullivan _, map_quasi, ?_, ?_⟩
  · ext x
    rfl
  · ext x
    rfl

def X (t : ℚ) : V.{u} t := ⟨0,1,0,0⟩

theorem X_gr (t : ℚ) : X.{u} t ∈ gr t 2 := by simp [X,memgr]

theorem X_closed (t : ℚ) : (alg t).d (X.{u} t) = 0 :=
  (closed_iff _).mpr rfl

theorem no_ret : ¬ HasPathRetraction mapF.{u} := by
  rintro ⟨r,⟨H⟩⟩
  have hsq : X.{u} 0 * X 0 = 0 := by
    apply veq <;> simp [ma,mb,mc,me,X,za,zb,zc,ze]
  have hr : r.alg (X 0) ∈ gr 1 2 := r.graded 2 _ (X_gr 0)
  have hr_zero : r.alg (X 0) = 0 := by
    have hmul : r.alg (X 0) * r.alg (X 0) = 0 := by
      rw [← map_mul, hsq, map_zero]
    have ha := (memgr.mp hr).1 (by decide)
    have hc := (memgr.mp hr).2.2.1 (by decide)
    have he := (memgr.mp hr).2.2.2 (by decide)
    have hb := congrArg V.e hmul
    simp only [me,ze,ha,he,mul_zero,zero_add,one_mul] at hb
    apply veq ha _ hc he
    exact mul_self_eq_zero.mp hb
  have hproj : mapF.alg (X.{u} 1) = X 0 := rfl
  have hp0 : H.p (X 1) 0 = 0 := by
    rw [H.at_zero]
    change r.alg (mapF.alg (X 1)) = 0
    rw [hproj, hr_zero]
  have hq (n : ℕ) : H.q (X 1) n = 0 := by
    have h : H.q (X 1) n ∈ gr 1 1 := H.q_grade 1 n (X 1) (X_gr 1)
    rw [memgr] at h
    exact veq (h.1 (by decide)) (h.2.1 (by decide))
      (h.2.2.1 (by decide)) (h.2.2.2 (by decide))
  have hp_succ (n : ℕ) : H.p (X 1) (n+1) = 0 := by
    have hh := H.q_d 2 n (X 1) (X_gr 1)
    rw [X_closed, map_zero, Finsupp.zero_apply, hq, map_zero] at hh
    norm_num at hh
    have hn : (n+1 : ℚ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hh.symm).resolve_left hn
  have hp : H.p (X 1) = 0 := by
    ext n
    rw [Finsupp.zero_apply]
    cases n with
    | zero => exact hp0
    | succ n => exact hp_succ n
  have he := H.at_one (X 1)
  rw [hp, Finsupp.sum_zero_index] at he
  change (0 : V.{u} 1) = X 1 at he
  have hf := congrArg V.b he
  change (0 : ℚ) = 1 at hf
  norm_num at hf

end OMA.Aux_mo_485101

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485101.main) := by
  intro h
  exact OMA.Aux_mo_485101.no_ret ((h OMA.Aux_mo_485101.mapF).mp OMA.Aux_mo_485101.model_ret)
