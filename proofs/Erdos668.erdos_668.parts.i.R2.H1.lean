import OMAReductions.R_Erdos668_erdos_668_parts_i_R2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sym
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Data.Finset.Max
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset

-- Proof of step Erdos668.erdos_668.parts.i.R2.H1

namespace SCLine
open Finset
open scoped Classical
noncomputable section

theorem coordinate {x v c : ℂ} (hv : ‖v‖ = 1) (j : ℕ) :
    dist (x + j • v) c = ‖(x-c)/v + (j:ℂ)‖ := by
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have eq : (x + j • v - c)/v = (x-c)/v + (j:ℂ) := by
    rw [add_sub_right_comm,nsmul_eq_mul,add_div,mul_div_cancel_right₀ _ hv']
  rw [← eq,norm_div,hv,div_one,dist_eq_norm]

theorem identify {w : ℂ} {i j : ℕ} (he : ‖w + (i:ℂ)‖ = ‖w + (j:ℂ)‖)
    (hs : (0 ≤ w.re + (i:ℝ)) ↔ (0 ≤ w.re + (j:ℝ))) : i = j := by
  have h := congrArg (fun t : ℝ => t^2) he
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.natCast_re,Complex.natCast_im] at h
  have hf : ((i:ℝ)-j) * (w.re+i+(w.re+j)) = 0 := by linarith
  apply Nat.cast_injective (R := ℝ)
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  · by_cases h₁ : 0 ≤ w.re + (i:ℝ)
    · linarith [hs.mp h₁]
    · linarith [mt hs.mpr h₁]

theorem line {P : Finset ℂ} {x v c : ℂ} (hv : ‖v‖ = 1)
    (h : ∀ j : ℕ, j ≤ 2 * (P.image fun y => dist y c).card → x + j • v ∈ P) : False := by
  let R := P.image fun y => dist y c
  let S := range (2 * R.card + 1)
  let w := (x-c)/v
  let f (j : ℕ) := (dist (x + j • v) c,decide (0 ≤ w.re + (j:ℝ)))
  let T : Finset (ℝ × Bool) := R ×ˢ ({true,false} : Finset Bool)
  have hm : Set.MapsTo f S T := by
    intro j hj
    change f j ∈ R ×ˢ ({true,false} : Finset Bool)
    rw [mem_product]
    exact ⟨mem_image_of_mem (fun y => dist y c) (h j (Nat.le_of_lt_succ (mem_range.mp hj))),
      by cases (f j).2 <;> simp⟩
  have hi : Set.InjOn f S := by
    intro i _ j _ he
    have hr : dist (x + i • v) c = dist (x + j • v) c := congrArg Prod.fst he
    rw [coordinate hv,coordinate hv] at hr
    apply identify hr
    have hs : decide (0 ≤ w.re + (i:ℝ)) = decide (0 ≤ w.re + (j:ℝ)) := congrArg Prod.snd he
    simpa only [decide_eq_decide] using hs
  have H := card_le_card_of_injOn f hm hi
  simp [S,T,card_product] at H
  omega

end
end SCLine

-- GeometryRows
namespace GeometryRows
open Finset
open scoped Classical
noncomputable section

def rot : ℂ := ⟨1/2, Real.sqrt 3 / 2⟩

theorem lengths : ‖rot‖ = 1 ∧ ‖rot - 1‖ = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
    Complex.normSq_apply] <;> simp [rot] <;> nlinarith

def fresh (P : Finset ℂ) (z : ℂ) := z ∉ P ∧
  ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ dist z a = 1 ∧ dist z b = 1

def nbr (P : Finset ℂ) (z : ℂ) := P.filter fun a => dist z a = 1

def back (z a : ℂ) (j : ℕ) (second : Bool) : ℂ × ℂ :=
  let d := if second then z-a else (z-a)/rot
  let x := if second then a - (j+1) • (rot*d) else a - j • (z-a)
  (x,x+d)

def codes (P : Finset ℂ) (q : ℕ) (z : ℂ) :=
  ((nbr P z) ×ˢ (range (2*q) ×ˢ (univ : Finset Bool))).image
    fun t => back z t.1 t.2.1 t.2.2

theorem code_card {P : Finset ℂ} {z : ℂ} (q : ℕ) (h : (nbr P z).card ≤ 2) :
    (codes P q z).card ≤ 8*q := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem walk (P : Finset ℂ) (c x d : ℂ) (hx : x ∈ P) (hy : x+d ∈ P)
    (hd : ‖d‖ = 1) :
    ∃ z : ℂ, fresh P z ∧ (x,x+d) ∈ codes P (P.image (fun y => dist y c)).card z := by
  let v := rot*d
  have hv : ‖v‖ = 1 := by rw [show v = rot*d from rfl,norm_mul,lengths.1,hd,one_mul]
  have hdiff : ‖v-d‖ = 1 := by
    rw [show v-d = (rot-1)*d by unfold v; ring,norm_mul,lengths.2,hd,one_mul]
  have hrot : rot ≠ 0 := norm_ne_zero_iff.mp (lengths.1 ▸ (by norm_num : (1:ℝ) ≠ 0))
  let q := (P.image (fun y => dist y c)).card
  by_contra no
  have rows (j : ℕ) (hj : j ≤ 2*q) : x+j • v ∈ P ∧ x+j • v+d ∈ P := by
    induction j with
    | zero => simpa using And.intro hx hy
    | succ j ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      let a := x+j • v
      have e₁ : dist (a+v) a = 1 := by rw [dist_eq_norm,add_sub_cancel_left,hv]
      have e₂ : dist (a+v) (a+d) = 1 := by rw [dist_add_left,dist_eq_norm,hdiff]
      have e₃ : dist (a+v+d) (a+d) = 1 := by rw [dist_add_right,e₁]
      have e₄ : dist (a+v+d) (a+v) = 1 := by rw [dist_eq_norm,add_sub_cancel_left,hd]
      have step₁ : a+v ∈ P := by
        by_contra h
        have hne : a ≠ a+d := by
          intro eq
          have : d = 0 := by simpa using (add_left_cancel (eq.symm.trans (add_zero a).symm))
          simp [this] at hd
        apply no
        refine ⟨a+v,⟨h,a,ha,a+d,hb,hne,e₁,e₂⟩,mem_image.mpr ⟨(a,j,false),?_,?_⟩⟩
        · exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,e₁⟩,
            mem_product.mpr ⟨mem_range.mpr hj,mem_univ _⟩⟩
        · have hdiv : v/rot = d := by rw [div_eq_iff hrot]; exact mul_comm _ _
          change back (a+v) a j false = _
          simp [back,add_sub_cancel_left,hdiv,a]
      have step₂ : a+v+d ∈ P := by
        by_contra h
        have hne : a+v ≠ a+d := by intro he; rw [he,dist_self] at e₂; exact zero_ne_one e₂
        apply no
        refine ⟨a+v+d,⟨h,a+v,step₁,a+d,hb,hne,e₄,e₃⟩,
          mem_image.mpr ⟨(a+v,j,true),?_,?_⟩⟩
        · exact mem_product.mpr ⟨mem_filter.mpr ⟨step₁,e₄⟩,
            mem_product.mpr ⟨mem_range.mpr hj,mem_univ _⟩⟩
        · change back (a+v+d) (a+v) j true = _
          have ev : a+v - (j+1) • (rot*d) = x := by
            change x+j • v+v - (j+1) • v = x
            rw [succ_nsmul]; abel
          simp only [back,if_true,add_sub_cancel_left,ev]
      rw [succ_nsmul,← add_assoc]
      exact ⟨step₁,step₂⟩
  exact SCLine.line (P := P) (x := x) (c := c) hv (fun j hj => (rows j hj).1)

theorem total (P : Finset ℂ) (c : ℂ)
    (cap : ∀ z, fresh P z → (nbr P z).card ≤ 2) :
    ∃ F : Finset ℂ, (∀ z ∈ F, fresh P z) ∧
      ((P ×ˢ P).filter fun p => dist p.1 p.2 = 1).card ≤
        F.card * (8 * (P.image (fun y => dist y c)).card) := by
  let W := (P ×ˢ P).filter fun p => dist p.1 p.2 = 1
  let q := (P.image (fun y => dist y c)).card
  have pick (e : ↥W) : ∃ z, fresh P z ∧ e.val ∈ codes P q z := by
    rcases e with ⟨⟨x,y⟩,h⟩
    obtain ⟨hxy,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change dist x y = 1 at hd
    have hnorm : ‖y-x‖ = 1 := by rw [← dist_eq_norm,dist_comm,hd]
    simpa [q] using walk P c x (y-x) hx (by simpa using hy) hnorm
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice pick
  let F := W.attach.image f
  have all (z) (hz : z ∈ F) : fresh P z := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    exact (hf e).1
  have sub : W ⊆ F.biUnion (codes P q) := by
    intro u hu
    let e : ↥W := ⟨u,hu⟩
    exact mem_biUnion.mpr ⟨f e,mem_image_of_mem _ (mem_attach W e),(hf e).2⟩
  refine ⟨F,all,(card_le_card sub).trans (card_biUnion_le.trans ?_)⟩
  have b := sum_le_sum (s := F) (fun z hz => code_card q (cap z (all z hz)))
  simpa only [sum_const,Nat.nsmul_eq_mul] using b

end
end GeometryRows

-- GeometryClasses
namespace GeometryClasses
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [MetricSpace X]

def Related (A B : Finset X) := ∃ g : X ≃ᵢ X, g '' (A : Set X) = B
def extensions (F P : Finset X) (z : X) :=
  F.filter fun w => Related (insert z P) (insert w P)
def marks (Q P F : Finset X) (x : X) :=
  F.filter fun w => ∃ g : X ≃ᵢ X, g '' (Q : Set X) = (insert w P : Finset X) ∧ g x = w

theorem flip {A B : Finset X} (h : Related A B) : Related B A := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g.symm,?_⟩
  have e := congrArg (Set.image (fun t => g.symm t)) hg
  simpa [Set.image_image, Function.comp_def] using e.symm

theorem mem {Q T : Finset X} (g : X ≃ᵢ X)
    (hg : g '' (Q : Set X) = T) (a : X) : g a ∈ T ↔ a ∈ Q := by
  rw [← mem_coe, ← hg]
  constructor
  · rintro ⟨u,hu,e⟩
    exact g.injective e ▸ (show u ∈ Q from hu)
  · exact fun ha => ⟨a,ha,rfl⟩

theorem del {Q P : Finset X} {x w : X} (hw : w ∉ P) (g : X ≃ᵢ X)
    (hg : g '' (Q : Set X) = (insert w P : Finset X)) (gx : g x = w)
    (a : X) : g a ∈ P ↔ a ∈ Q ∧ a ≠ x := by
  have e := mem g hg a
  rw [mem_insert,← gx,g.injective.eq_iff] at e
  by_cases h : a = x
  · simp [h,gx,hw]
  simp [h] at e
  simp [h,e]

theorem mark_bound {P F : Finset X} {s : ℕ}
    (outside : ∀ w ∈ F, w ∉ P)
    (orb : ∀ z : X, ∃ B : Finset X, B.card ≤ 2*s ∧
      ∀ g : X ≃ᵢ X, g '' (P : Set X) = P → g z ∈ B)
    (Q : Finset X) (x : X) : (marks Q P F x).card ≤ 2*s := by
  by_cases h : (marks Q P F x).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨h₀,g,hg,gx⟩ := mem_filter.mp hv
    obtain ⟨B,hB,keep⟩ := orb v
    apply le_trans _ hB
    apply card_le_card
    intro w hw
    obtain ⟨h₁,f,hf,fx⟩ := mem_filter.mp hw
    let k := g.symm.trans f
    have e (a : X) : k a ∈ P ↔ a ∈ P := by
      change f (g.symm a) ∈ P ↔ _
      rw [del (outside w h₁) f hf fx, ← del (outside v h₀) g hg gx,g.apply_symm_apply]
    have onto : k '' (P : Set X) = P := by
      ext t
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact (e a).2 ha
      · intro ht
        exact ⟨k.symm t,(e _).1 (by simpa using ht),k.apply_symm_apply t⟩
    have b := keep k onto
    simpa [k,← gx,fx] using b
  simp [not_nonempty_iff_eq_empty.mp h]

theorem cap_class {P F : Finset X} {s r : ℕ}
    (outside : ∀ w ∈ F, w ∉ P)
    (orb : ∀ z : X, ∃ B : Finset X, B.card ≤ 2*s ∧
      ∀ g : X ≃ᵢ X, g '' (P : Set X) = P → g z ∈ B)
    (z : X) (D : Finset X) (d : D.card ≤ r)
    (mark : ∀ w ∈ F, ∀ g : X ≃ᵢ X, g '' (↑(insert z P : Finset X) : Set X) =
       (insert w P : Finset X) → g.symm w ∈ D) :
    (extensions F P z).card ≤ r*(2*s) := by
  let E := marks (insert z P) P F
  have sub : extensions F P z ⊆ D.biUnion E := by
    intro w hw
    obtain ⟨hf,g,hg⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨g.symm w,mark w hf g hg,
      mem_filter.mpr ⟨hf,g,hg,g.apply_symm_apply _⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have b := sum_le_sum (s := D) (fun x _ => mark_bound outside orb (insert z P) x)
  rw [sum_const,Nat.nsmul_eq_mul] at b
  exact b.trans (Nat.mul_le_mul_right (2*s) d)

theorem choose_many (P F : Finset X) (b : ℕ)
    (cap : ∀ z ∈ F, (extensions F P z).card ≤ b)
    (k : ℕ) (enough : ∀ j < k, j*b < F.card) :
    ∃ z : Fin k → X, (∀ i, z i ∈ F) ∧
      ∀ i j, i ≠ j → ¬ Related (insert (z i) P) (insert (z j) P) := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨z,hz,ne⟩ := ih (fun j hj => enough j (Nat.lt_succ_of_lt hj))
    let U := (univ : Finset (Fin k)).biUnion fun i => extensions F P (z i)
    have bound : U.card ≤ k*b := by
      apply card_biUnion_le.trans
      have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => cap _ (hz i))
      simpa only [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] using h
    have missed : ¬ F ⊆ U := fun h => (enough k (Nat.lt_succ_self k)).not_ge
      ((card_le_card h).trans bound)
    obtain ⟨w,hw,out⟩ := not_subset.mp missed
    have fresh (i : Fin k) : ¬ Related (insert (z i) P) (insert w P) := by
      intro h
      exact out (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hw,h⟩⟩)
    refine ⟨Fin.cons w z,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hz i
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ] at *
      · exact (h rfl).elim
      · exact fun t => fresh _ (flip t)
      · exact fresh _
      · exact ne _ _ (fun t => h (congrArg Fin.succ t))

end
end GeometryClasses

-- GeometryPlane
/- Local signatures follow FormalConjecturesForMathlib/Geometry/Metric.lean
   and ErdosProblems/90.lean at 9097e2f90e66. -/
namespace GeometryPlane
open Finset
open scoped Classical
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def e : ℂ ≃ᵢ Plane := Complex.orthonormalBasisOneI.repr.toIsometryEquiv

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def count (s : Finset X) : ℕ := (s.sym2.filter fun p => dist p.out.1 p.out.2 = 1).card
def counts (n : ℕ) : Set ℕ := {count s | (s : Finset Plane) (_ : s.card = n)}
def maximum (n : ℕ) : ℕ := sSup (counts n)

theorem d_out (a b : X) : dist s(a,b).out.1 s(a,b).out.2 = dist a b := by
  have hout : s(s(a,b).out.1, s(a,b).out.2) = s(a,b) := Quot.out_eq s(a,b)
  rcases Sym2.eq_iff.mp hout with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k]
  · rw [h,k,dist_comm]

theorem transport [DecidableEq Y] (g : X ≃ᵢ Y) (A : Finset X) : count (A.image g) = count A := by
  have inj : Function.Injective (Sym2.map g) := by
    have li : Function.LeftInverse (Sym2.map g.symm) (Sym2.map g) := by
      intro x
      induction x using Sym2.inductionOn with
      | _ a b => simp
    exact li.injective
  have eq (p : Sym2 X) : dist (Sym2.map g p).out.1 (Sym2.map g p).out.2 =
      dist p.out.1 p.out.2 := by
    induction p using Sym2.inductionOn with
    | _ a b => rw [Sym2.map_mk, d_out, d_out, g.dist_eq]
  unfold count
  rw [sym2_image, filter_image, card_image_of_injective _ inj]
  simp only [eq]

theorem max_eq (P : Finset ℂ)
    (opt : ∀ S : Finset ℂ, S.card = P.card → count S ≤ count P) :
    maximum P.card = count P := by
  have hmax : IsGreatest (counts P.card) (count P) := by
    constructor
    · exact ⟨P.image e, card_image_of_injective _ e.injective, transport e P⟩
    · rintro _ ⟨S,hS,rfl⟩
      rw [← transport e.symm S]
      exact opt _ ((card_image_of_injective _ e.symm.injective).trans hS)
  exact hmax.csSup_eq

theorem pullback {A B : Finset ℂ} (g : Plane ≃ᵢ Plane)
    (h : g '' ((A.image e : Finset Plane) : Set Plane) = (B.image e : Finset Plane)) :
    ∃ f : ℂ ≃ᵢ ℂ, f '' (A : Set ℂ) = B := by
  refine ⟨(e.trans g).trans e.symm, ?_⟩
  rw [coe_image, coe_image] at h
  change (e.symm ∘ g ∘ e) '' (A : Set ℂ) = B
  have heq := congrArg (Set.image (fun p : Plane => e.symm p)) h
  simpa [Set.image_image, Function.comp_def] using heq

def many (n : ℕ) : Prop :=
  ∀ m : ℕ, ∃ A : Fin m → Finset Plane,
    (∀ i, (A i).card = n ∧ count (A i) = maximum n) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : Plane ≃ᵢ Plane, f '' (A i : Set Plane) = A j

theorem convert_many (P : Finset ℂ)
    (opt : ∀ S : Finset ℂ, S.card = P.card → count S ≤ count P)
    (alt : ∀ m : ℕ, ∃ S : Fin m → Finset ℂ,
      (∀ i, (S i).card = P.card ∧ count (S i) = count P) ∧
      ∀ i j, i ≠ j → ¬ ∃ g : ℂ ≃ᵢ ℂ, g '' (S i : Set ℂ) = S j) :
    many P.card := by
  intro m
  obtain ⟨S,hs,ne⟩ := alt m
  refine ⟨fun i => (S i).image e, fun i => ⟨?_,?_⟩, ?_⟩
  · exact (card_image_of_injective _ e.injective).trans (hs i).1
  · exact (transport e (S i)).trans ((hs i).2.trans (max_eq P opt).symm)
  · rintro i j hij ⟨g,hg⟩
    exact ne i j hij (pullback g hg)

end
end GeometryPlane

-- SH002
/- An inward replacement obstruction. Definitions follow FormalConjecturesForMathlib
Geometry/Metric.lean and FormalConjectures/ErdosProblems/91.lean at 9097e2f90e66.
Here they are parametrized by the ambient metric space. -/
namespace SH002
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [MetricSpace X]

def palette (A : Finset X) : Finset ℝ :=
  A.offDiag.image fun t : X × X => dist t.1 t.2

def minimum (X : Type*) [MetricSpace X] (n : ℕ) :=
  sInf {m : ℕ | ∃ S : Finset X, S.card = n ∧ (palette S).card = m}

def optimal (A : Finset X) (n : ℕ) :=
  A.card = n ∧ (palette A).card = minimum X n

def unique (X : Type*) [MetricSpace X] (n : ℕ) :=
  ∀ A B : Finset X, optimal A n → optimal B n → ∃ f : X ≃ᵈ X, f '' (A : Set X) = B

def row (A : Finset X) (p : X) : ℝ := ∑ t ∈ A, dist p t ^ 2

def energy (A : Finset X) : ℝ := ∑ p ∈ A, row A p

theorem mem_palette {A : Finset X} {r : ℝ} :
    r ∈ palette A ↔ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = r := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hoff,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hoff
    exact ⟨p,hp,q,hq,hne,rfl⟩
  · rintro ⟨p,hp,q,hq,hne,rfl⟩
    exact mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp,hq,hne⟩,rfl⟩

theorem positive {A : Finset X} {r : ℝ} (h : r ∈ palette A) : 0 < r := by
  obtain ⟨p,_,q,_,hne,rfl⟩ := mem_palette.mp h
  exact dist_pos.mpr hne

theorem rigid {A B : Finset X} (hn : (palette A).Nonempty)
    (hs : palette B ⊆ palette A) (f : X ≃ᵈ X) (hf : f '' (A : Set X) = B) :
    (Dilation.ratio f : ℝ) = 1 := by
  have hmaps (x : X) (hx : x ∈ A) : f x ∈ B := by
    change f x ∈ (B : Set X)
    rw [← hf]
    exact ⟨x,hx,rfl⟩
  have him (r : ℝ) (hr : r ∈ palette A) :
      (Dilation.ratio f : ℝ) * r ∈ palette A := by
    obtain ⟨p,hp,q,hq,hne,rfl⟩ := mem_palette.mp hr
    exact hs (mem_palette.mpr ⟨f p,hmaps _ hp,f q,hmaps _ hq,
      fun h => hne (f.injective h), Dilation.dist_eq f p q⟩)
  rcases lt_trichotomy (Dilation.ratio f : ℝ) 1 with h|h|h
  · have hl := min'_mem (palette A) hn
    exact False.elim ((mul_lt_of_lt_one_left (positive hl) h).not_ge
      (min'_le _ _ (him _ hl)))
  · exact h
  · have hh := max'_mem (palette A) hn
    exact False.elim ((lt_mul_of_one_lt_left (positive hh) h).not_ge
      (le_max' _ _ (him _ hh)))

theorem equal_energy {A B : Finset X} (hn : (palette A).Nonempty)
    (hs : palette B ⊆ palette A) (f : X ≃ᵈ X) (hf : f '' (A : Set X) = B) :
    energy B = energy A := by
  have hr := rigid hn hs f hf
  have him : A.image f = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hf]
  rw [← him, energy, energy, sum_image f.injective.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [row, row, sum_image f.injective.injOn]
  exact sum_congr rfl fun t _ => by rw [Dilation.dist_eq, hr, one_mul]

theorem energy_insert {C : Finset X} {p : X} (hp : p ∉ C) :
    energy (insert p C) = energy C + 2 * row C p := by
  unfold energy row
  rw [sum_insert hp]
  simp_rw [sum_insert hp, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [sum_add_distrib]
  simp_rw [dist_comm _ p]
  ring

theorem replacement {C : Finset X} {p y : X} (h : ∀ t ∈ C, dist y t ∈ palette (insert p C)) :
    palette (insert y C) ⊆ palette (insert p C) := by
  intro r hr
  obtain ⟨x,hx,z,hz,hne,rfl⟩ := mem_palette.mp hr
  rcases mem_insert.mp hx with rfl|hxC
  · rcases mem_insert.mp hz with rfl|hzC
    · exact (hne rfl).elim
    · exact h z hzC
  · rcases mem_insert.mp hz with rfl|hzC
    · rw [dist_comm]
      exact h x hxC
    · exact mem_palette.mpr ⟨x,mem_insert_of_mem hxC,z,mem_insert_of_mem hzC,hne,rfl⟩

theorem balance {C : Finset X} {p y : X} {n : ℕ} (hc : C.Nonempty)
    (hp : p ∉ C) (hy : y ∉ C) (ha : optimal (insert p C) n) (hu : unique X n)
    (h : ∀ t ∈ C, dist y t ∈ palette (insert p C)) :
    row (insert p C) y = row (insert p C) p + dist y p ^ 2 := by
  have hs := replacement h
  have he : (insert y C).card = n := by
    rw [← ha.1, card_insert_of_notMem hy, card_insert_of_notMem hp]
  have hb : optimal (insert y C) n := by
    refine ⟨he,le_antisymm ((card_le_card hs).trans_eq ha.2) ?_⟩
    exact Nat.sInf_le ⟨insert y C,he,rfl⟩
  obtain ⟨f,hf⟩ := hu _ _ ha hb
  obtain ⟨t,ht⟩ := hc
  have hn : (palette (insert p C)).Nonempty :=
    ⟨dist p t,mem_palette.mpr ⟨p,mem_insert_self _ _,t,mem_insert_of_mem ht,
      fun hpt => hp (hpt.symm ▸ ht),rfl⟩⟩
  have heq := equal_energy hn hs f hf
  rw [energy_insert hy, energy_insert hp] at heq
  unfold row at *
  rw [sum_insert hp, sum_insert hp, dist_self]
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem spread {A : Finset V} {c : V} (hc : ∑ t ∈ A, (t - c) = 0) (x : V) :
    row A x = (A.card : ℝ) * dist x c ^ 2 + row A c := by
  have hf (t : V) : dist x t ^ 2 =
      dist x c ^ 2 - 2 * inner ℝ (x-c) (t-c) + dist c t ^ 2 := by
    rw [dist_comm c t,dist_eq_norm,dist_eq_norm,dist_eq_norm,
      ← sub_sub_sub_cancel_right x t c,norm_sub_sq_real]
  unfold row
  rw [sum_congr (s₁ := A) rfl (fun t _ => hf t)]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← inner_sum,hc]
  simp

theorem inward {C : Finset V} {p y c : V} {n : ℕ} (hc : C.Nonempty)
    (hp : p ∉ C) (hy : y ∉ C) (hne : y ≠ p) (ha : optimal (insert p C) n)
    (h : ∀ t ∈ C, dist y t ∈ palette (insert p C))
    (hcent : ∑ t ∈ insert p C, (t - c) = 0) (hin : dist y c ≤ dist p c) :
    ¬ unique V n := by
  intro hu
  have heq := balance hc hp hy ha hu h
  rw [spread hcent y, spread hcent p] at heq
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hin 2)
    (Nat.cast_nonneg (α := ℝ) (insert p C).card)
  linarith [sq_pos_of_pos (dist_pos.mpr hne)]

end
end SH002

-- SH006
/- The geometry lead suggested comparing the two different centroids.
The core has n-2 points and is allowed to be empty. -/
namespace SH006
open Finset SH002
open scoped Classical
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def center (B : Finset V) := (B.card : ℝ)⁻¹ • ∑ t ∈ B, t

theorem centering {B : Finset V} (hb : B.Nonempty) :
    ∑ t ∈ B, (t - center B) = 0 := by
  have h : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hb).ne'
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, center,
    smul_inv_smul₀ h, sub_self]

theorem centers_differ {C : Finset V} {a b : V} (ha : a ∉ C) (hb : b ∉ C) (hne : a ≠ b) :
    center (insert a C) ≠ center (insert b C) := by
  intro h
  unfold center at h
  rw [sum_insert ha, sum_insert hb, card_insert_of_notMem ha, card_insert_of_notMem hb] at h
  have hn : (↑(C.card+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero C.card
  have he := congrArg (fun t : V => (↑(C.card+1) : ℝ) • t) h
  simp only [smul_inv_smul₀ hn] at he
  exact hne (add_right_cancel he)

theorem ring_of_sites {A B : Finset V} {n : ℕ} (ho : optimal A n) (hu : unique V n)
    (hN : (palette A).Nonempty) (hb : B.Nonempty) (hc : B.card + 1 = n)
    {x y : V} (hx : x ∉ B) (hy : y ∉ B)
    (hsx : palette (insert x B) ⊆ palette A) (hsy : palette (insert y B) ⊆ palette A) :
    dist x (center B) = dist y (center B) := by
  have aux (z : V) (hz : z ∉ B) (hs : palette (insert z B) ⊆ palette A) :
      energy B + 2 * ((B.card : ℝ) * dist z (center B) ^ 2 + row B (center B)) = energy A := by
    have hcard : (insert z B).card = n := (card_insert_of_notMem hz).trans hc
    have hopt : optimal (insert z B) n := by
      refine ⟨hcard,le_antisymm ((card_le_card hs).trans_eq ho.2) ?_⟩
      exact Nat.sInf_le ⟨insert z B,hcard,rfl⟩
    obtain ⟨f,hf⟩ := hu _ _ ho hopt
    have heq := equal_energy hN hs f hf
    rw [energy_insert hz, spread (centering hb)] at heq
    exact heq
  have hh : (B.card : ℝ) * dist x (center B) ^ 2 =
      (B.card : ℝ) * dist y (center B) ^ 2 := by
    linarith only [aux x hx hsx,aux y hy hsy]
  have hne : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hb).ne'
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (mul_left_cancel₀ hne hh)

def completes (A C : Finset V) (a x : V) :=
  a ∉ C ∧ x ∉ insert a C ∧ palette (insert x (insert a C)) ⊆ palette A

theorem no_three [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 2)
    {A C : Finset V} {n : ℕ} (ho : optimal A n) (hc : C.card + 2 = n)
    {a b x y z : V} (hab : a ≠ b) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hax : completes A C a x) (hay : completes A C a y) (haz : completes A C a z)
    (hbx : completes A C b x) (hby : completes A C b y) (hbz : completes A C b z) :
    ¬ unique V n := by
  intro hu
  have hxa : x ≠ a := fun he => hax.2.1 (he.symm ▸ mem_insert_self _ _)
  have hN : (palette A).Nonempty :=
    ⟨dist x a, hax.2.2 (mem_palette.mpr ⟨x,mem_insert_self _ _,a,
      mem_insert_of_mem (mem_insert_self _ _),hxa,rfl⟩)⟩
  have hpos {u t : V} (hux : completes A C u x) (hut : completes A C u t) :
      dist t (center (insert u C)) = dist x (center (insert u C)) := by
    exact ring_of_sites ho hu hN (insert_nonempty u C)
      (by rw [card_insert_of_notMem hux.1]; exact hc)
      hut.2.1 hux.2.1 hut.2.2 hux.2.2
  have hdif := centers_differ hax.1 hbx.1 hab
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hdif hxy
    rfl (hpos hax hay) (hpos hax haz) rfl (hpos hbx hby) (hpos hbx hbz) with h|h
  · exact hzx h
  · exact hzy h

end
end SH006

-- SHOrbit
/- Centroid symmetry orbit bound for both completion problems. -/
namespace SHOrbit
open Finset SH002 SH006
open scoped Classical
noncomputable section

def q (A : Finset ℂ) := (A.image fun x => dist x (center A)).card

theorem fixes {A : Finset ℂ} (hA : A.Nonempty) (g : ℂ ≃ᵢ ℂ)
    (hg : g '' (A : Set ℂ) = A) : g (center A) = center A := by
  have him : A.image g = A := by
    apply coe_injective
    rw [coe_image,hg]
  have he : row A (g (center A)) = row A (center A) := by
    calc
      _ = row (A.image g) (g (center A)) := by rw [him]
      _ = _ := by
        rw [row,row,sum_image g.injective.injOn]
        exact sum_congr rfl (fun t _ => by rw [g.dist_eq])
  rw [spread (centering hA)] at he
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  have hz : (A.card : ℝ) * dist (g (center A)) (center A) ^ 2 = 0 := by linarith only [he]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hn))

theorem cover (c : ℂ) (r s : ℝ) (b : ℂ) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧ ∀ z : ℂ, c ≠ b → dist z c = r → dist z b = s → z ∈ F := by
  by_cases h : ∃ u : ℂ, dist u c = r ∧ dist u b = s
  · obtain ⟨u,hu,hb⟩ := h
    by_cases h' : ∃ v : ℂ, dist v c = r ∧ dist v b = s ∧ u ≠ v
    · obtain ⟨v,hv,hw,hne⟩ := h'
      refine ⟨{u,v},card_le_two,?_⟩
      intro z hcb hc hd
      have hdim : Module.finrank ℝ ℂ = 2 := by
        rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
      simpa only [mem_insert,mem_singleton] using
        EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim
          hcb hne hu hv hc hb hw hd
    · refine ⟨{u},by simp,?_⟩
      intro z _ hc hd
      exact mem_singleton.mpr (Classical.byContradiction fun hn => h' ⟨z,hc,hd,Ne.symm hn⟩)
  · exact ⟨∅,by simp,fun z _ hc hd => False.elim (h ⟨z,hc,hd⟩)⟩

theorem small (A : Finset ℂ) (hA : 2 ≤ A.card) :
    ∃ x ∈ A, x ≠ center A ∧
      q A * (A.filter (fun b => dist b (center A) = dist x (center A))).card ≤ 2*A.card := by
  let r := fun x => dist x (center A)
  let T := A.image r
  let U := T.erase 0
  let pop := fun t => (A.filter (fun x => r x = t)).card
  have hu : U.Nonempty := by
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hA
    by_cases he : a = center A
    · have hne : b ≠ center A := fun h => hab (he.trans h.symm)
      exact ⟨r b,mem_erase.mpr ⟨dist_ne_zero.mpr hne,mem_image_of_mem r hb⟩⟩
    · exact ⟨r a,mem_erase.mpr ⟨dist_ne_zero.mpr he,mem_image_of_mem r ha⟩⟩
  let W := U.image pop
  have hw : W.Nonempty := hu.image pop
  obtain ⟨t,ht,htm⟩ := mem_image.mp (W.min'_mem hw)
  obtain ⟨hn,ht'⟩ := mem_erase.mp ht
  obtain ⟨x,hx,he⟩ := mem_image.mp ht'
  have hmin (b : ℝ) (hb : b ∈ U) : pop t ≤ pop b :=
    htm.le.trans (min'_le W _ (mem_image_of_mem pop hb))
  have hsum : U.card * pop t ≤ A.card := by
    calc
      _ = ∑ _b ∈ U, pop t := by simp
      _ ≤ ∑ b ∈ U, pop b := sum_le_sum hmin
      _ ≤ _ := by
        unfold pop
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
  have hsmall : pop t ≤ A.card := card_filter_le _ _
  have hcard : T.card ≤ U.card + 1 := by
    unfold U
    by_cases hz : (0:ℝ) ∈ T
    · rw [card_erase_of_mem hz]; omega
    · rw [erase_eq_of_notMem hz]; omega
  refine ⟨x,hx,dist_ne_zero.mp (fun h => hn (he.symm.trans h)),?_⟩
  change T.card * pop (r x) ≤ 2*A.card
  rw [he]
  have hh := Nat.mul_le_mul_right (pop t) hcard
  rw [add_mul,one_mul] at hh
  omega

theorem orbit (A : Finset ℂ) (hA : 2 ≤ A.card) :
    ∃ s : ℕ, q A * s ≤ 2 * A.card ∧ ∀ z : ℂ, ∃ F : Finset ℂ, F.card ≤ 2*s ∧
      ∀ g : ℂ ≃ᵢ ℂ, g '' (A : Set ℂ) = A → g z ∈ F := by
  obtain ⟨x,hx,hn,hs⟩ := small A hA
  let B := A.filter (fun b => dist b (center A) = dist x (center A))
  refine ⟨B.card,hs,?_⟩
  intro z
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice (cover (center A) (dist z (center A)) (dist z x))
  refine ⟨B.biUnion F,?_,?_⟩
  · calc
      _ ≤ ∑ b ∈ B, (F b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ B, (2 : ℕ) := sum_le_sum (fun b _ => (hF b).1)
      _ = _ := by simp [mul_comm]
  · intro g hg
    have hc := fixes ⟨x,hx⟩ g hg
    have he (w : ℂ) : dist (g w) (center A) = dist w (center A) := by
      simpa only [hc] using g.dist_eq w (center A)
    have hmem : g x ∈ A := by
      change g x ∈ (A : Set ℂ)
      rw [← hg]
      exact ⟨x,hx,rfl⟩
    have hn' : center A ≠ g x := fun h => hn (g.injective (h.symm.trans hc.symm))
    exact mem_biUnion.mpr ⟨g x,mem_filter.mpr ⟨hmem,he x⟩,(hF _).2 _ hn' (he z) (g.dist_eq z x)⟩

end
end SHOrbit

-- UN003
/-
UN003 counts the consequences of an anchored copy construction.
Indices run over k+1 groups, each of size b. E and C count internal edges and contacts.
The geometric construction that supplies the comparison inequalities is a separate premise.
-/
namespace UnitCopies

open Finset
variable {k b h d : ℕ} {E C : Fin (k+1) → ℕ}

def Compare (k b h : ℕ) (E C : Fin (k+1) → ℕ) : Prop :=
  ∀ i, (k+1) * E i + C i + b * h ≤ ∑ j, (E j + C j)

theorem sum_compare (E C : Fin (k+1) → ℕ) (b h : ℕ) :
    (∑ i, ((k+1) * E i + C i + b * h)) =
    (k+1) * (∑ i, E i) + (∑ i, C i) + (k+1) * (b * h) := by
  simp [sum_add_distrib, ← mul_sum]

theorem budget (cmp : Compare k b h E C) :
    (k+1) * b * h ≤ k * (∑ i, C i) := by
  have hs := sum_le_sum (s := univ) (fun i _ => cmp i)
  rw [sum_compare, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      sum_add_distrib, mul_add, add_mul k 1 (∑ i, C i), one_mul] at hs
  rw [mul_assoc]
  omega

theorem cap (lim : ∀ i, C i ≤ d * b) : (∑ i, C i) ≤ (k+1) * (d*b) := by
  simpa using sum_le_sum (s := univ) (fun i _ => lim i)

theorem bound (pos : 0 < b) (lim : ∀ i, C i ≤ d * b)
    (cmp : Compare k b h E C) : h ≤ d * k := by
  have hs := (budget cmp).trans (Nat.mul_le_mul_left k (cap lim))
  rw [show k * ((k+1) * (d*b)) = (k+1) * b * (d*k) by ring] at hs
  exact Nat.le_of_mul_le_mul_left hs (Nat.mul_pos (Nat.succ_pos k) pos)

theorem saturated (kp : 0 < k) (lim : ∀ i, C i ≤ d * b)
    (cmp : Compare k b (d*k) E C) :
    (∀ i, C i = d*b) ∧
    (∀ i, (k+1)*E i + C i + b*(d*k) = ∑ j, (E j + C j)) := by
  have hs := budget cmp
  rw [show (k+1) * b * (d*k) = k * ((k+1) * (d*b)) by ring] at hs
  have eq := le_antisymm (cap lim) (Nat.le_of_mul_le_mul_left hs kp)
  constructor
  · have eq' : (∑ i, C i) = (∑ _i : Fin (k+1), d*b) := by simpa using eq
    exact fun i => (sum_eq_sum_iff_of_le (fun i _ => lim i)).mp eq' i (mem_univ i)
  · have eq' : (∑ i, ((k+1) * E i + C i + b * (d*k))) =
        (∑ _i : Fin (k+1), ∑ j, (E j + C j)) := by
      rw [sum_compare, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
          sum_add_distrib, eq]
      ring
    exact fun i => (sum_eq_sum_iff_of_le (fun i _ => cmp i)).mp eq' i (mem_univ i)

theorem nine {E C : Fin 9 → ℕ} (pos : 0 < b) (lim : ∀ i, C i ≤ 2 * b)
    (cmp : Compare 8 b 18 E C) : False := by
  have := bound pos lim cmp
  omega

theorem seven {E C : Fin 7 → ℕ} (lim : ∀ i, C i ≤ 2*b)
    (cmp : Compare 6 b 12 E C) :
    (∀ i, C i = 2*b) ∧
    (∀ i, 7*E i + C i + b*12 = ∑ j, (E j + C j)) :=
  saturated (k := 6) (by decide) lim cmp

end UnitCopies

-- UN005
/- Collision-free anchored copies and the complete lower count, with ordered pairs. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

def edge (a b : ℂ) : ℕ := if dist a b = 1 then 1 else 0
def contacts (A B : Finset ℂ) : ℕ := ∑ a ∈ A, ∑ b ∈ B, edge a b
def place (z : ℂ) (p : ℂ × ℂ) := p.1 + z * p.2
def copies (A Q : Finset ℂ) (z : ℂ) := (A ×ˢ Q).image (place z)
def domain (A Q R : Finset ℂ) := A ×ˢ Q ∪ R ×ˢ ({0} : Finset ℂ)
def bad (D : Finset (ℂ × ℂ)) : Finset ℂ :=
  (D ×ˢ D).image fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)
def family (A Q R : Finset ℂ) (z : ℂ) := copies A Q z ∪ R

variable {A Q R : Finset ℂ} {z : ℂ}

theorem fresh {D : Finset (ℂ × ℂ)} (hz : z ∉ bad D) :
    Set.InjOn (place z) D := by
  rintro ⟨a,u⟩ ha ⟨b,v⟩ hb eq
  change a + z * u = b + z * v at eq
  by_cases h : u = v
  · subst v
    exact Prod.ext (add_right_cancel eq) rfl
  · exfalso
    apply hz
    apply mem_image.mpr
    refine ⟨((a,u),(b,v)), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    change (b-a) / (u-v) = z
    rw [div_eq_iff (sub_ne_zero.mpr h), mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (z*u) a]; exact eq.symm)

theorem separated (hz : z ∉ bad (domain A Q R)) (dis : Disjoint A R) :
    Disjoint (copies A Q z) R := by
  apply disjoint_left.mpr
  intro x hx hr
  obtain ⟨⟨a,u⟩,h,rfl⟩ := mem_image.mp hx
  have same := fresh hz (x₁ := (a,u)) (mem_union_left _ h)
    (x₂ := (place z (a,u), 0)) (mem_union_right _ (mem_product.mpr ⟨hr, mem_singleton_self _⟩))
    (by simp [place])
  have first : a = place z (a,u) := congrArg Prod.fst same
  exact disjoint_left.mp dis ((mem_product.mp h).1) (by rw [first]; exact hr)

theorem anchored (zero : 0 ∈ Q) : A ⊆ copies A Q z := by
  intro a ha
  exact mem_image.mpr ⟨(a,0),mem_product.mpr ⟨ha,zero⟩,by simp [place]⟩

theorem edge_lower (hz : ‖z‖ = 1) (a b p q : ℂ) :
    (if q = p then edge a b else 0) + (if b = a then edge p q else 0) ≤
    edge (place z (a,p)) (place z (b,q)) := by
  by_cases hp : q = p
  · subst q
    simp [edge, place, dist_add_right]
  by_cases ha : b = a
  · subst b
    simp [hp, edge, place, dist_eq_norm, ← mul_sub, hz]
  simp [hp,ha]

theorem product (hz : ‖z‖ = 1) (inj : Set.InjOn (place z) (A ×ˢ Q : Finset _)) :
    Q.card * contacts A A + A.card * contacts Q Q ≤ contacts (copies A Q z) (copies A Q z) := by
  unfold contacts copies
  rw [sum_image inj]
  simp_rw [sum_image inj, sum_product]
  have row (a : ℂ) (ha : a ∈ A) (p : ℂ) (hp : p ∈ Q) :
      (∑ b ∈ A, edge a b) + (∑ q ∈ Q, edge p q) ≤
        ∑ b ∈ A, ∑ q ∈ Q, edge (place z (a,p)) (place z (b,q)) := by
    have lb := sum_le_sum (s := A) (fun b _ =>
      sum_le_sum (s := Q) (fun q _ => edge_lower hz a b p q))
    simpa [sum_add_distrib, ← ite_sum_zero, hp, ha] using lb
  have result := sum_le_sum (s := A) (fun a ha => sum_le_sum (s := Q) (row a ha))
  simpa [sum_add_distrib, ← mul_sum] using result

theorem split (dis : Disjoint A R) : contacts (A ∪ R) (A ∪ R) =
    contacts A A + contacts A R + contacts R A + contacts R R := by
  unfold contacts
  rw [sum_union dis]
  simp_rw [sum_union dis, sum_add_distrib]
  ring

theorem construction (zero : 0 ∈ Q) (dis : Disjoint A R)
    (hz : ‖z‖ = 1) (avoid : z ∉ bad (domain A Q R)) :
    (family A Q R z).card = A.card * Q.card + R.card ∧
    Q.card * contacts A A + A.card * contacts Q Q + contacts A R + contacts R A + contacts R R ≤
      contacts (family A Q R z) (family A Q R z) := by
  have inj : Set.InjOn (place z) (A ×ˢ Q : Finset _) :=
    fun _ hx _ hy => fresh avoid (mem_union_left _ hx) (mem_union_left _ hy)
  have sep := separated avoid dis
  have inc : A ⊆ copies A Q z := anchored zero
  unfold family
  constructor
  · rw [card_union_of_disjoint sep, copies, card_image_of_injOn inj, card_product]
  · rw [split sep]
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (product hz inj) ?_) ?_) _
    · exact sum_le_sum_of_subset inc
    · exact sum_le_sum (fun _ _ => sum_le_sum_of_subset inc)

theorem witness {a q y : ℂ} (ha : a ∈ A) (hq : q ∈ Q) (hy : y ∈ R) :
    ∃ x ∈ family A Q R z, ∃ w ∈ family A Q R z,
      dist x w ^ 2 = dist (a + z * q) y ^ 2 :=
  ⟨a + z * q, mem_union_left _ (mem_image.mpr
    ⟨(a,q),mem_product.mpr ⟨ha,hq⟩,rfl⟩),y,mem_union_right _ hy,rfl⟩

end
end UnitAnchors

-- UN006
/- Conversion to the unordered-pair definition from FormalConjecturesForMathlib/Geometry/Metric.lean. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

def unitDistNum (s : Finset ℂ) : ℕ := (s.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)).card
def ordered (s : Finset ℂ) : Finset (ℂ × ℂ) :=
  (s ×ˢ s).filter fun p => dist p.1 p.2 = 1

theorem ordered_card (A : Finset ℂ) : contacts A A = (ordered A).card := by
  unfold contacts edge ordered
  rw [← sum_product' (f := fun a b : ℂ => if dist a b = 1 then (1:ℕ) else 0)]
  simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]

theorem dist_out (a b : ℂ) : dist s(a,b).out.1 s(a,b).out.2 = dist a b := by
  have hout : s(s(a,b).out.1, s(a,b).out.2) = s(a,b) := Quot.out_eq s(a,b)
  rcases Sym2.eq_iff.mp hout with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k]
  · rw [h,k,dist_comm]

theorem two (A : Finset ℂ) (e : Sym2 ℂ) (he : e ∈ A.sym2)
    (h : dist e.out.1 e.out.2 = 1) :
    ((ordered A).filter fun p => s(p.1,p.2) = e).card = 2 := by
  have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
  have left := mem_sym2_iff.mp he _ (Sym2.out_fst_mem e)
  have right := mem_sym2_iff.mp he _ (Sym2.out_snd_mem e)
  have diff : e.out ≠ e.out.swap := by
    intro eq
    have same : e.out.1 = e.out.2 := congrArg Prod.fst eq
    rw [same, dist_self] at h
    exact zero_ne_one h
  have fiber : ((ordered A).filter fun p => s(p.1,p.2) = e) = {e.out, e.out.swap} := by
    ext p
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hp
      exact (Sym2.mk_eq_mk_iff (p := p) (q := e.out)).mp
        (hp.2.trans hout.symm)
    · rintro (rfl | rfl)
      · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨left,right⟩, h⟩,
          hout⟩
      · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨right,left⟩, (dist_comm _ _).trans h⟩,
          Sym2.eq_swap.trans hout⟩
  rw [fiber, card_pair diff]

theorem double (A : Finset ℂ) : contacts A A = 2 * unitDistNum A := by
  let U := A.sym2.filter fun p => dist p.out.1 p.out.2 = 1
  have maps : Set.MapsTo (fun p : ℂ × ℂ => s(p.1,p.2)) (ordered A : Set _) (U : Set _) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp mem), (dist_out _ _).trans h⟩
  rw [ordered_card, card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _e ∈ U, (2 : ℕ) :=
      sum_congr rfl fun e he => two A e (mem_filter.mp he).1 (mem_filter.mp he).2
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]; rfl

theorem symmetric (A R : Finset ℂ) : contacts R A = contacts A R := by
  unfold contacts edge
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => by rw [dist_comm]

theorem unordered_construction {A Q R : Finset ℂ} {z : ℂ}
    (zero : 0 ∈ Q) (dis : Disjoint A R)
    (hz : ‖z‖ = 1) (avoid : z ∉ bad (domain A Q R)) :
    (family A Q R z).card = A.card * Q.card + R.card ∧
    Q.card * unitDistNum A + contacts A R + A.card * unitDistNum Q + unitDistNum R ≤
      unitDistNum (family A Q R z) := by
  obtain ⟨card,low⟩ := construction zero dis hz avoid
  rw [double, double, double, double, symmetric A R, ← mul_assoc, ← mul_assoc,
    mul_comm Q.card 2, mul_comm A.card 2, mul_assoc, mul_assoc 2 A.card] at low
  exact ⟨card,by omega⟩

end
end UnitAnchors

-- UN007
/- Exact triangle and hexagonal wheel. A second rotated triangle gives the nine-point set. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

def pt (r : ℤ × ℤ) : ℂ := ⟨(r.1 : ℝ)/2, (r.2 : ℝ)*Real.sqrt 3/2⟩
def adj (r s : ℤ × ℤ) : Prop := (r.1-s.1)^2 + 3*(r.2-s.2)^2 = 4
instance (r s : ℤ × ℤ) : Decidable (adj r s) := by unfold adj; infer_instance
def tally (B : Finset (ℤ × ℤ)) : ℕ := ∑ i ∈ B, ∑ j ∈ B, if adj i j then 1 else 0

theorem pt_inj : Function.Injective pt := by
  intro x y h
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [pt] at r i
  have r' : (x.1 : ℝ) = (y.1 : ℝ) := by linarith
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have i' : (x.2 : ℝ) * Real.sqrt 3 = (y.2 : ℝ) * Real.sqrt 3 := by linarith
  exact Prod.ext (by exact_mod_cast r') (by exact_mod_cast mul_right_cancel₀ hs i')

theorem pt_adj (r s : ℤ × ℤ) : dist (pt r) (pt s) = 1 ↔ adj r s := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_eq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [pt]
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have formula :
      ((r.1 : ℝ)/2 - s.1/2) * (r.1/2 - (s.1 : ℝ)/2) +
      ((r.2 : ℝ)*Real.sqrt 3/2 - s.2*Real.sqrt 3/2) *
        ((r.2 : ℝ)*Real.sqrt 3/2 - s.2*Real.sqrt 3/2) =
      (((r.1 : ℝ) - s.1)^2 + 3*((r.2 : ℝ) - s.2)^2)/4 := by
    ring_nf
    rw [h]
    ring
  rw [formula, div_eq_iff (by norm_num : (4 : ℝ) ≠ 0), one_mul]
  unfold adj
  norm_cast

theorem tally_exact (B : Finset (ℤ × ℤ)) :
    (B.image pt).card = B.card ∧ 2 * unitDistNum (B.image pt) = tally B := by
  refine ⟨card_image_of_injective B pt_inj, ?_⟩
  rw [← double, contacts, sum_image pt_inj.injOn]
  simp_rw [sum_image pt_inj.injOn]
  simp [tally, edge, pt_adj]

def triangle : Finset (ℤ × ℤ) := {(0,0),(2,0),(1,1)}
def wheel : Finset (ℤ × ℤ) := {(0,0),(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)}

theorem wheel_data :
    0 ∈ wheel.image pt ∧ 1 ∈ wheel.image pt ∧
    (wheel.image pt).card = 7 ∧ unitDistNum (wheel.image pt) = 12 := by
  have hw : wheel.card = 7 ∧ tally wheel = 24 := by decide +kernel
  obtain ⟨hc,hu⟩ := tally_exact wheel
  exact ⟨mem_image.mpr ⟨(0,0),by decide,by apply Complex.ext <;> norm_num [pt]⟩,
    mem_image.mpr ⟨(2,0),by decide,by apply Complex.ext <;> norm_num [pt]⟩,
    hc.trans hw.1,by omega⟩

theorem triangle_data :
    0 ∈ triangle.image pt ∧ (triangle.image pt).card = 3 ∧
    unitDistNum (triangle.image pt) = 3 := by
  have ht : triangle.card = 3 ∧ tally triangle = 6 := by decide +kernel
  obtain ⟨hc,hu⟩ := tally_exact triangle
  exact ⟨mem_image.mpr ⟨(0,0),by decide,by apply Complex.ext <;> norm_num [pt]⟩,
    hc.trans ht.1,by omega⟩

theorem nine_template (inf : {z : ℂ | ‖z‖ = 1}.Infinite) :
    ∃ Q : Finset ℂ, 0 ∈ Q ∧ Q.card = 9 ∧ 18 ≤ unitDistNum Q := by
  let T := triangle.image pt
  obtain ⟨z,hz,avoid⟩ := (inf.sdiff (bad (domain T T ∅)).finite_toSet).nonempty
  obtain ⟨h0,hc,hu⟩ : 0 ∈ T ∧ T.card = 3 ∧ unitDistNum T = 3 := triangle_data
  obtain ⟨card,low⟩ := unordered_construction (A := T) (R := ∅) h0
    (disjoint_empty_right _) hz avoid
  rw [hc,card_empty] at card
  rw [hc,hu] at low
  exact ⟨family T T ∅ z,mem_union_left _ (anchored h0 h0),card,by omega⟩

end
end UnitAnchors

-- GeometryFlex
namespace GeometryFlex
open scoped Classical
variable {X T : Type*} [MetricSpace X]

noncomputable def lengths (A : Finset X) : Finset ℝ :=
  (A ×ˢ A).image fun u => dist u.1 u.2 ^ 2

theorem invariant {A B : Finset X} (g : X ≃ᵢ X) (hg : g '' (A : Set X) = B) :
    lengths A = lengths B := by
  ext r
  simp only [lengths, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    have mem (z) (hz : z ∈ A) : g z ∈ B :=
      show g z ∈ (B : Set X) from hg ▸ Set.mem_image_of_mem g hz
    exact ⟨g x,g y,⟨mem x hx, mem y hy⟩,by rw [g.dist_eq]⟩
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    obtain ⟨u,hu,rfl⟩ := show x ∈ g '' (A : Set X) by rw [hg]; exact hx
    obtain ⟨v,hv,rfl⟩ := show y ∈ g '' (A : Set X) by rw [hg]; exact hy
    exact ⟨u,v,⟨hu,hv⟩,by rw [g.dist_eq]⟩

theorem select (Good : Finset X → Prop)
    (fresh : ∀ F : Finset ℝ, ∃ A : Finset X, Good A ∧ ∃ r ∈ lengths A, r ∉ F) (m : ℕ) :
    ∃ A : Fin m → Finset X, (∀ i, Good (A i)) ∧ Function.Injective (fun i => lengths (A i)) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨A,hA,inj⟩ := ih
    obtain ⟨B,hB,r,hr,miss⟩ := fresh (Finset.univ.biUnion fun i => lengths (A i))
    have diff (i : Fin m) : lengths B ≠ lengths (A i) := by
      intro e
      exact miss (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,e ▸ hr⟩)
    refine ⟨Fin.cons B A, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hB
      | succ i => simpa using hA i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [diff, Ne.symm (diff _), inj.eq_iff]

theorem many (Good : Finset X → Prop) (S bad : Set T) (f : T → ℝ)
    (hs : S.Infinite) (hb : bad.Finite)
    (fib : ∀ r, {t ∈ S | f t = r}.Finite)
    (make : ∀ t ∈ S, t ∉ bad → ∃ A : Finset X, Good A ∧ ∃ x ∈ A, ∃ y ∈ A, dist x y ^ 2 = f t)
    (m : ℕ) :
    ∃ A : Fin m → Finset X, (∀ i, Good (A i)) ∧
      ∀ i j, i ≠ j → ¬ ∃ g : X ≃ᵢ X, g '' (A i : Set X) = A j := by
  have fresh (F : Finset ℝ) : ∃ A : Finset X, Good A ∧ ∃ r ∈ lengths A, r ∉ F := by
    have hf : (⋃ r ∈ (F : Set ℝ), {t ∈ S | f t = r}).Finite :=
      F.finite_toSet.biUnion (fun r _ => fib r)
    obtain ⟨t,ht,hn⟩ := (hs.sdiff (hb.union hf)).nonempty
    obtain ⟨A,hA,x,hx,y,hy,he⟩ := make t ht (fun h => hn (Or.inl h))
    refine ⟨A,hA,f t,Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,he⟩,?_⟩
    exact fun h => hn (Or.inr (Set.mem_biUnion h ⟨ht,rfl⟩))
  obtain ⟨A,hA,inj⟩ := select Good fresh m
  refine ⟨A,hA,?_⟩
  rintro i j hne ⟨g,hg⟩
  exact hne (inj (invariant g hg))

end GeometryFlex

-- GeometryCircle
namespace GeometryCircle
open scoped ComplexConjugate
open UnitAnchors

theorem infinite_circle : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let u : ℝ → ℂ := fun t => (t + Complex.I) / (t - Complex.I)
  have ne (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
    intro h
    have e := congrArg Complex.im h
    simp at e
  have inj : Function.Injective u := by
    intro a b h
    have eq := (div_eq_div_iff (ne a) (ne b)).mp h
    have e := congrArg Complex.im eq
    simp [Complex.mul_im] at e
    linarith
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨t,rfl⟩
  change ‖((t : ℂ) + Complex.I) / (t - Complex.I)‖ = 1
  have eq : ‖(t : ℂ) + Complex.I‖ = ‖(t : ℂ) - Complex.I‖ := by
    simpa using Complex.norm_conj ((t : ℂ) - Complex.I)
  rw [norm_div,eq,div_self (norm_ne_zero_iff.mpr (ne t))]

theorem pair {a y q z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (he : dist (a + z*q) y ^ 2 = dist (a + w*q) y ^ 2) :
    z = w ∨ z*w*q*conj (a-y) = (a-y)*conj q := by
  have hz' : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hw' : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
  rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, add_sub_right_comm a (w*q)] at he
  have he' := congrArg Complex.ofReal he
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_mul] at he'
  have prod : (z - w) * (z*w*q*conj (a-y) - (a-y)*conj q) = 0 := by
    linear_combination z*w*he' - w*(a-y+z*q)*conj q*hz' + z*(a-y+w*q)*conj q*hw'
  simpa only [mul_eq_zero, sub_eq_zero] using prod

theorem fiber {a y q : ℂ} (ha : a ≠ y) (hq : q ≠ 0) (r : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ dist (a + z*q) y ^ 2 = r}.Finite := by
  by_cases h : ∃ w : ℂ, ‖w‖ = 1 ∧ dist (a + w*q) y ^ 2 = r
  · obtain ⟨w,hw,e⟩ := h
    have hn : w ≠ 0 := by intro he; simp [he] at hw
    have cn : conj (a-y) ≠ 0 := by
      intro hzero
      have hh := congrArg (starRingEnd ℂ) hzero
      apply sub_ne_zero.mpr ha
      simpa only [starRingEnd_self_apply, map_zero] using hh
    refine ((Set.finite_singleton (((a-y)*conj q) / (w*q*conj (a-y)))).insert w).subset ?_
    intro z hz
    rcases pair hz.1 hw (hz.2.trans e.symm) with hzw | ht
    · exact Or.inl hzw
    · exact Or.inr ((eq_div_iff (mul_ne_zero (mul_ne_zero hn hq) cn)).mpr (by
        simpa only [mul_assoc] using ht))
  · exact Set.finite_empty.subset (fun z hz => False.elim (h ⟨z,hz⟩))

theorem many (Good : Finset ℂ → Prop) {A Q R : Finset ℂ} {a y q : ℂ}
    (ha : a ∈ A) (hq : q ∈ Q) (hy : y ∈ R) (hne : a ≠ y) (hnq : q ≠ 0)
    (valid : ∀ z : ℂ, ‖z‖ = 1 → z ∉ bad (domain A Q R) → Good (family A Q R z))
    (m : ℕ) :
    ∃ S : Fin m → Finset ℂ, (∀ i, Good (S i)) ∧
      ∀ i j, i ≠ j → ¬ ∃ g : ℂ ≃ᵢ ℂ, g '' (S i : Set ℂ) = S j := by
  apply GeometryFlex.many Good _ _ (fun z => dist (a + z*q) y ^ 2) infinite_circle
    (bad (domain A Q R)).finite_toSet (fiber hne hnq) _ m
  exact fun z hz hv => ⟨family A Q R z,valid z hz hv,witness ha hq hy⟩

end GeometryCircle

-- UN008
/- Anchored comparison and noncongruence under explicit cardinal and edge decompositions. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

def Optimal (P : Finset ℂ) : Prop :=
  ∀ S : Finset ℂ, S.card = P.card → unitDistNum S ≤ unitDistNum P

def Good (P S : Finset ℂ) : Prop :=
  S.card = P.card ∧ unitDistNum S = unitDistNum P

def Alternatives (P : Finset ℂ) : Prop :=
  ∀ m : ℕ, ∃ S : Fin m → Finset ℂ, (∀ i, Good P (S i)) ∧
    ∀ i j, i ≠ j → ¬ ∃ g : ℂ ≃ᵢ ℂ, g '' (S i : Set ℂ) = S j

structure Accounting (k b : ℕ) (P R : Finset ℂ) (B : Fin k → Finset ℂ) : Prop where
  pos : 0 < b
  sizes : ∀ i, (B i).card = b
  dis : ∀ i, Disjoint (B i) R
  cap : ∀ i, contacts (B i) R ≤ 2*b
  cardinal : P.card = b*k + R.card
  total : unitDistNum P = (∑ i, (unitDistNum (B i) + contacts (B i) R)) + unitDistNum R

variable {k b : ℕ} {P Q R : Finset ℂ}

theorem compare {h : ℕ} {B : Fin (k+1) → Finset ℂ}
    (opt : Optimal P) (pack : Accounting (k+1) b P R B)
    (q0 : 0 ∈ Q) (qc : Q.card = k+1) (qe : h ≤ unitDistNum Q) :
    UnitCopies.Compare k b h (fun i => unitDistNum (B i)) (fun i => contacts (B i) R) := by
  intro i
  obtain ⟨z,hz,avoid⟩ := (GeometryCircle.infinite_circle.sdiff
    (bad (domain (B i) Q R)).finite_toSet).nonempty
  obtain ⟨card,low⟩ := unordered_construction q0 (pack.dis i) hz avoid
  rw [pack.sizes i, qc, ← pack.cardinal] at card
  rw [pack.sizes i,qc] at low
  have high := opt _ card
  rw [pack.total] at high
  have bound := Nat.mul_le_mul_left b qe
  change (k+1) * unitDistNum (B i) + contacts (B i) R + b * h ≤
    ∑ j, (unitDistNum (B j) + contacts (B j) R)
  omega

theorem impossible {B : Fin 9 → Finset ℂ}
    (opt : Optimal P) (pack : Accounting 9 b P R B) : False := by
  obtain ⟨Q,q0,qc,qe⟩ := nine_template GeometryCircle.infinite_circle
  exact UnitCopies.nine pack.pos pack.cap (compare (k := 8) opt pack q0 qc qe)

theorem flexible {B : Fin 7 → Finset ℂ}
    (opt : Optimal P) (pack : Accounting 7 b P R B) : Alternatives P := by
  obtain ⟨q0,q1,qc,qe⟩ := wheel_data
  obtain ⟨saturated,eq⟩ := UnitCopies.seven pack.cap
    (compare (k := 6) opt pack q0 qc qe.ge)
  have hr : R.Nonempty := by
    by_contra bad
    have hc := saturated 0
    rw [not_nonempty_iff_eq_empty.mp bad] at hc
    have bp := pack.pos
    simp [contacts] at hc
    omega
  obtain ⟨y,hy⟩ := hr
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B 0).card by rw [pack.sizes]; exact pack.pos)
  have hne : a ≠ y := fun h => disjoint_left.mp (pack.dis 0) ha (h.symm ▸ hy)
  apply GeometryCircle.many (Good P) ha q1 hy hne one_ne_zero
  intro z hz avoid
  obtain ⟨card,low⟩ := unordered_construction q0 (pack.dis 0) hz avoid
  rw [pack.sizes 0,qc, ← pack.cardinal] at card
  rw [pack.sizes 0,qc,qe] at low
  refine ⟨card,le_antisymm (opt _ card) ?_⟩
  rw [pack.total, ← eq 0]
  exact low

end
end UnitAnchors

-- UN009
/- Derive accounting identities directly from sets partitioned by a separating remainder. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

structure Pieces (k b : ℕ) (P R : Finset ℂ) (B : Fin k → Finset ℂ) : Prop where
  pos : 0 < b
  sizes : ∀ i, (B i).card = b
  dis : ∀ i, Disjoint (B i) R
  separate : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  noEdge : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, dist x y ≠ 1
  cap : ∀ i, contacts (B i) R ≤ 2*b
  cover : P = univ.biUnion B ∪ R

variable {k b : ℕ} {P R : Finset ℂ} {B : Fin k → Finset ℂ}

theorem Pieces.union_dis (p : Pieces k b P R B) : Disjoint (univ.biUnion B) R := by
  apply disjoint_left.mpr
  intro x hx hr
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (p.dis i) hi hr

theorem Pieces.sizes_sum (p : Pieces k b P R B) : P.card = b*k + R.card := by
  have pair : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B :=
    fun i _ j _ => p.separate i j
  rw [p.cover, card_union_of_disjoint p.union_dis, card_biUnion (s := univ) pair]
  simp [p.sizes, mul_comm]

theorem Pieces.rows (p : Pieces k b P R B) (X : Finset ℂ) :
    contacts (univ.biUnion B) X = ∑ i, contacts (B i) X := by
  unfold contacts
  exact sum_biUnion (fun i _ j _ => p.separate i j)

theorem Pieces.diagonal (p : Pieces k b P R B) (i : Fin k) :
    contacts (B i) (univ.biUnion B) = contacts (B i) (B i) := by
  rw [symmetric, p.rows]
  refine sum_eq_single_of_mem i (mem_univ i) ?_
  intro j _ h
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  exact if_neg (p.noEdge j i h x hx y hy)

theorem Pieces.total (p : Pieces k b P R B) :
    unitDistNum P = (∑ i, (unitDistNum (B i) + contacts (B i) R)) + unitDistNum R := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← double, p.cover, split p.union_dis, symmetric (univ.biUnion B) R]
  rw [p.rows, p.rows R]
  simp_rw [p.diagonal, double]
  rw [sum_add_distrib, ← mul_sum]
  ring

theorem Pieces.accounting (p : Pieces k b P R B) : Accounting k b P R B :=
  ⟨p.pos,p.sizes,p.dis,p.cap,p.sizes_sum,p.total⟩

theorem no_nine {B : Fin 9 → Finset ℂ}
    (opt : Optimal P) (p : Pieces 9 b P R B) : False :=
  impossible opt p.accounting

theorem many_seven {B : Fin 7 → Finset ℂ}
    (opt : Optimal P) (p : Pieces 7 b P R B) : Alternatives P :=
  flexible opt p.accounting

end
end UnitAnchors

-- UN014
/- Greedy extraction of singleton pieces. Exact two-contact extensions at a small increment. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section

def low (P : Finset ℂ) := P.filter fun x => contacts {x} P ≤ 2

theorem degree_card (x : ℂ) (P : Finset ℂ) :
    contacts {x} P = (P.filter fun y => dist x y = 1).card := by
  unfold contacts edge
  rw [sum_singleton, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]

variable {P S : Finset ℂ} {x y z : ℂ}

theorem greedy_low (k : ℕ) (sub : S ⊆ low P) (n : 3*k < S.card) :
    ∃ f : Fin (k+1) → ℂ, (∀ i, f i ∈ S) ∧
      ∀ i j, i ≠ j → f i ≠ f j ∧ dist (f i) (f j) ≠ 1 := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨fun _ => x,fun _ => hx,fun i j h => (h (by omega)).elim⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    let U := P.filter fun y => dist x y = 1
    let B := insert x U
    have small : U.card ≤ 2 := (degree_card x P) ▸ (mem_filter.mp (sub hx)).2
    have bound : B.card ≤ 3 := (card_insert_le x U).trans (by omega)
    have le : S.card ≤ (S \ B).card + B.card := card_le_card_sdiff_add_card
    obtain ⟨f,mem,pair⟩ := ih (S := S \ B)
      (fun _ h => sub (mem_sdiff.mp h).1) (by omega)
    have valid (i) : f i ∈ S := (mem_sdiff.mp (mem i)).1
    have apart (i) : x ≠ f i ∧ dist x (f i) ≠ 1 := by
      have out := (mem_sdiff.mp (mem i)).2
      exact ⟨fun e => out (mem_insert.mpr (.inl e.symm)),
        fun h => out (mem_insert.mpr (.inr (mem_filter.mpr
          ⟨(mem_filter.mp (sub (valid i))).1,h⟩)))⟩
    let g : Fin (k+1+1) → ℂ := Fin.cons x f
    refine ⟨g,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using hx
      · simpa [g] using valid j
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j
        simpa [g] using apart b
      · refine Fin.cases (fun _ => ?_) (fun b h => ?_) j
        · simpa [g,dist_comm x] using And.intro (apart a).1.symm (apart a).2
        · simpa [g] using pair a b (fun e => h (congrArg Fin.succ e))

theorem low_bound (opt : Optimal P) : (low P).card ≤ 24 := by
  by_contra! large
  obtain ⟨f,mem,pair⟩ := greedy_low 8 (Subset.refl (low P)) large
  let B : Fin 9 → Finset ℂ := fun i => {f i}
  let R := P \ univ.biUnion B
  apply no_nine (B := B) (b := 1) (R := R) opt
  refine ⟨by decide,fun _ => card_singleton _,?_,?_,?_,?_,?_⟩
  · intro i
    exact disjoint_left.mpr fun x hx hr =>
      (mem_sdiff.mp hr).2 (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
  · intro i j h
    exact disjoint_left.mpr fun x hx hy => (pair i j h).1
      ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hy))
  · intro i j h x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact (pair i j h).2
  · intro i
    refine le_trans ?_ (mem_filter.mp (mem i)).2
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset (show R ⊆ P from sdiff_subset)
  · symm
    apply union_sdiff_of_subset
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    rw [mem_singleton.mp hi]
    exact (mem_filter.mp (mem i)).1

theorem insert_count (hz : z ∉ P) :
    unitDistNum (insert z P) = unitDistNum P + contacts {z} P := by
  have dis : Disjoint {z} P := by simpa using hz
  have self : contacts {z} {z} = 0 := by simp [contacts,edge]
  have h := split dis
  rw [self,symmetric {z} P,double P,singleton_union,double] at h
  omega

theorem fresh_insert
    (inc : ∀ S : Finset ℂ, S.card = P.card + 1 → unitDistNum S ≤ unitDistNum P + 2)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (hz : z ∉ P)
    (dx : dist z x = 1) (dy : dist z y = 1) :
    Optimal (insert z P) ∧ unitDistNum (insert z P) = unitDistNum P + 2 ∧
      z ∈ low (insert z P) ∧ ∀ a ∈ P, dist z a = 1 ↔ a = x ∨ a = y := by
  have card := card_insert_of_notMem hz
  have upper := inc _ card
  rw [insert_count hz, degree_card] at upper
  let U := P.filter fun a => dist z a = 1
  have sub : ({x,y} : Finset ℂ) ⊆ U := by
    intro a ha
    rcases mem_insert.mp ha with rfl|e
    · exact mem_filter.mpr ⟨hx,dx⟩
    · rw [mem_singleton.mp e]
      exact mem_filter.mpr ⟨hy,dy⟩
  have eq : U = {x,y} := (eq_of_subset_of_card_le sub (by
    rw [card_pair hne]
    exact Nat.le_of_add_le_add_left upper)).symm
  have deg : contacts {z} P = 2 := (degree_card z P).trans (by
    change U.card = 2
    rw [eq, card_pair hne])
  have count := (insert_count hz).trans (congrArg (unitDistNum P + ·) deg)
  refine ⟨fun S hs => (inc S (hs.trans card)).trans count.ge,count,?_,?_⟩
  · refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
    rw [degree_card,filter_insert,if_neg (by simp),← degree_card,deg]
  · intro a ha
    have h : a ∈ U ↔ a = x ∨ a = y := by rw [eq,mem_insert,mem_singleton]
    simpa [U,ha] using h

end
end UnitAnchors

-- UN016
/- Anchoring one template vertex at any retained point gives uniform degree bounds. -/
namespace UnitAnchors
open Finset
open scoped Classical
noncomputable section
variable {A P D Q : Finset ℂ} {d k : ℕ}

theorem glue_one (ha : A.Nonempty) (q0 : 0 ∈ Q) :
    ∃ S : Finset ℂ, S.card + 1 = A.card + Q.card ∧
      unitDistNum A + unitDistNum Q ≤ unitDistNum S := by
  obtain ⟨x,hx⟩ := ha
  let R := A.erase x
  have dis : Disjoint {x} R := by simp [R]
  obtain ⟨z,hz,avoid⟩ := (GeometryCircle.infinite_circle.sdiff
    (bad (domain {x} Q R)).finite_toSet).nonempty
  obtain ⟨card,low⟩ := unordered_construction q0 dis hz avoid
  have eq : insert x R = A := insert_erase hx
  have cA : A.card = R.card + 1 := eq ▸ card_insert_of_notMem (show x ∉ R by simp [R])
  have uA := insert_count (show x ∉ R by simp [R])
  rw [eq] at uA
  rw [card_singleton,one_mul] at card low
  exact ⟨family {x} Q R z,by omega,by omega⟩

theorem triangles (d : ℕ) :
    ∃ Q : Finset ℂ, 0 ∈ Q ∧ Q.card = 3^d ∧ d * 3^d ≤ unitDistNum Q := by
  induction d with
  | zero => exact ⟨{0},by simp,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨A,a0,ac,ae⟩ := ih
    let T := triangle.image pt
    obtain ⟨t0,tc,te⟩ : 0 ∈ T ∧ T.card = 3 ∧ unitDistNum T = 3 := triangle_data
    obtain ⟨z,hz,avoid⟩ := (GeometryCircle.infinite_circle.sdiff
      (bad (domain A T ∅)).finite_toSet).nonempty
    obtain ⟨card,low⟩ := unordered_construction (A := A) t0 (disjoint_empty_right _) hz avoid
    rw [tc,ac,card_empty,add_zero,← pow_succ] at card
    rw [tc,ac,te] at low
    refine ⟨family A T ∅ z,mem_union_left _ (anchored t0 a0),card,?_⟩
    rw [pow_succ,add_mul,one_mul,← mul_assoc]
    omega

theorem removed_budget (sub : D ⊆ P) (cap : ∀ x ∈ D, contacts {x} P ≤ d) :
    unitDistNum P ≤ unitDistNum (P \ D) + D.card * d := by
  let R := P \ D
  have eq : D ∪ R = P := union_sdiff_of_subset sub
  have dis : Disjoint D R :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have total := split dis
  rw [eq,symmetric D R,double,double,double] at total
  have upper : contacts D P ≤ D.card * d := by
    have h := sum_le_sum (s := D) (fun x hx => cap x hx)
    simpa [contacts] using h
  have row : contacts D P = 2*unitDistNum D + contacts D R := by
    rw [← double,← eq]
    unfold contacts
    simp_rw [sum_union dis,sum_add_distrib]
  rw [row] at upper
  change unitDistNum P ≤ unitDistNum R + D.card*d
  omega

theorem template_cap (opt : Optimal P) (q0 : 0 ∈ Q) (qc : Q.card = k+1)
    (qe : k*d < unitDistNum Q) (large : k < P.card) :
    (P.filter fun x => contacts {x} P ≤ d).card < k := by
  by_contra! many
  obtain ⟨D,hD,card⟩ := exists_subset_card_eq many
  have sub : D ⊆ P := fun _ h => (mem_filter.mp (hD h)).1
  have orig := removed_budget sub (d := d) fun _ h => (mem_filter.mp (hD h)).2
  have size := card_sdiff_add_card_eq_card sub
  have nonempty : (P \ D).Nonempty := card_pos.mp (by omega)
  obtain ⟨S,count,edges⟩ := glue_one nonempty q0
  have bound := opt S (by omega)
  rw [card] at orig
  omega

theorem degree_limit (opt : Optimal P) (hd : 0 < d) (large : 3^d ≤ P.card) :
    (P.filter fun x => contacts {x} P ≤ d).card < 3^d - 1 := by
  obtain ⟨Q,q0,qc,qe⟩ := triangles d
  have pos : 0 < 3^d := by positivity
  have recov : 3^d - 1 + 1 = 3^d := by omega
  refine template_cap opt q0 (qc.trans recov.symm) ?_ (by omega)
  exact lt_of_lt_of_le (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) hd) qe

theorem low_seven (opt : Optimal P) (large : 9 ≤ P.card) : (low P).card ≤ 7 :=
  Nat.le_of_lt_succ (degree_limit (d := 2) opt (by decide) large)

end
end UnitAnchors

-- GeometryIncrement
namespace GeometryIncrement
open Finset UnitAnchors GeometryRows GeometryClasses GeometryPlane
open scoped Classical
noncomputable section

variable {P Q : Finset ℂ} {z : ℂ}

theorem degree_map (g : ℂ ≃ᵢ ℂ) (hg : g '' (Q : Set ℂ) = P) (h : z ∈ low P) :
    g.symm z ∈ low Q := by
  obtain ⟨hz,hd⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨(GeometryClasses.mem g hg _).mp (by simpa using hz),?_⟩
  rw [degree_card] at hd ⊢
  refine le_trans ?_ hd
  apply card_le_card_of_injOn g _ g.injective.injOn
  intro a ha
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨(GeometryClasses.mem g hg _).mpr ha,?_⟩
  simpa using (g.dist_eq (g.symm z) a).trans da

def small (P : Finset ℂ) := ∀ S : Finset ℂ, S.card = P.card + 1 →
    UnitAnchors.unitDistNum S ≤ UnitAnchors.unitDistNum P + 2

theorem insert_fresh (inc : small P) (h : fresh P z) :
    Optimal (insert z P) ∧ z ∈ low (insert z P) ∧ (nbr P z).card ≤ 2 := by
  obtain ⟨hz,x,hx,y,hy,hn,dx,dy⟩ := h
  obtain ⟨opt,_,hl,only⟩ := fresh_insert inc hx hy hn hz dx dy
  refine ⟨opt,hl,le_trans (card_le_card ?_) (card_le_two (a := x) (b := y))⟩
  intro a ha
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  simpa only [mem_insert,mem_singleton] using (only _ ha).mp da

theorem bound {u q s n m j r : ℕ} (h : 2*u ≤ n*(8*q)) (hs : q*s ≤ 2*m)
    (enough : 16*r*m*j < u) : j*(r*(2*s)) < n := by
  by_contra! le
  have contra : 2*u ≤ 2*(16*r*m*j) := calc
    _ ≤ n*(8*q) := h
    _ ≤ j*(r*(2*s))*(8*q) := Nat.mul_le_mul_right _ le
    _ = 16*r*j*(q*s) := by ring
    _ ≤ 16*r*j*(2*m) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring
  omega

theorem many_extensions (inc : small P) (hP : 2 ≤ P.card) (r k : ℕ)
    (cap : ∀ Q : Finset ℂ, Q.card = P.card+1 → Optimal Q → (low Q).card ≤ r)
    (enough : ∀ j < k, 16*r*P.card*j < UnitAnchors.unitDistNum P) :
    ∃ A : Fin k → Finset Plane,
      (∀ i, (A i).card = P.card+1 ∧ GeometryPlane.count (A i) = maximum (P.card+1)) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : Plane ≃ᵢ Plane, f '' (A i : Set Plane) = A j := by
  obtain ⟨s,hs,orb⟩ := SHOrbit.orbit P hP
  obtain ⟨F,hF,cover⟩ := GeometryRows.total P (SH006.center P)
    (fun _ h => (insert_fresh inc h).2.2)
  change (ordered P).card ≤ F.card * (8*SHOrbit.q P) at cover
  rw [← ordered_card,double] at cover
  have outside := fun w hw => (hF w hw).1
  have cls (z) (hz : z ∈ F) : (extensions F P z).card ≤ r*(2*s) := by
    apply cap_class outside orb z (low (insert z P))
      (cap _ (card_insert_of_notMem (outside z hz)) (insert_fresh inc (hF z hz)).1)
    exact fun w hw g hg => degree_map g hg (insert_fresh inc (hF w hw)).2.1
  obtain ⟨z,hz,ne⟩ := choose_many P F _ cls k (fun j hj => bound cover hs (enough j hj))
  let B := fun i => insert (z i) P
  refine ⟨fun i => (B i).image e,?_,?_⟩
  · intro i
    have card : (B i).card = P.card+1 := card_insert_of_notMem (outside _ (hz i))
    have opt : Optimal (B i) := (insert_fresh inc (hF _ (hz i))).1
    exact ⟨(card_image_of_injective _ e.injective).trans card,
      (transport e (B i)).trans ((max_eq _ opt).symm.trans (congrArg maximum card))⟩
  · rintro i j hij ⟨g,hg⟩
    exact ne i j hij (pullback g hg)

theorem attained (m : ℕ) : ∃ P : Finset ℂ, P.card = m ∧ Optimal P := by
  let V := (range (m*m+1)).filter fun j => ∃ P : Finset ℂ, P.card = m ∧ UnitAnchors.unitDistNum P = j
  have val (P : Finset ℂ) (h : P.card = m) : UnitAnchors.unitDistNum P ∈ V := by
    have b : (ordered P).card ≤ m*m := (card_filter_le _ _).trans
      (by rw [card_product,h])
    rw [← ordered_card,double] at b
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),P,h,rfl⟩
  have nonempty : V.Nonempty := by
    let S := (range m).image fun i : ℕ => (i : ℂ)
    exact ⟨_,val S ((card_image_of_injective _ Nat.cast_injective).trans (card_range _))⟩
  obtain ⟨P,hp,eq⟩ := (mem_filter.mp (max'_mem V nonempty)).2
  refine ⟨P,hp,fun S h => ?_⟩
  rw [eq]
  exact le_max' _ _ (val S (h.trans hp))

theorem from_max {m : ℕ} (hP : P.card = m) (opt : Optimal P)
    (inc : maximum (m+1) ≤ maximum m + 2) : small P := by
  intro S hS
  obtain ⟨Q,hq,oq⟩ := attained (m+1)
  subst m
  rw [max_eq P opt] at inc
  exact (oq S (hS.trans hq.symm)).trans (by
    change GeometryPlane.count Q ≤ GeometryPlane.count P + 2
    rw [← max_eq Q oq,hq]
    exact inc)

def atLeast (m k : ℕ) := ∃ A : Fin k → Finset Plane,
    (∀ i, (A i).card = m ∧ GeometryPlane.count (A i) = maximum m) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : Plane ≃ᵢ Plane, f '' (A i : Set Plane) = A j

theorem quantitative {m k : ℕ} (hm : 8 ≤ m) (inc : maximum (m+1) ≤ maximum m + 2)
    (enough : ∀ j < k, 112*m*j < maximum m) : atLeast (m+1) k := by
  obtain ⟨P,hP,opt⟩ := attained m
  have sm := from_max hP opt inc
  subst m
  rw [max_eq P opt] at enough
  exact many_extensions sm (by omega) 7 k (fun Q h o => low_seven o (by omega)) enough

theorem dense {d m : ℕ} (hd : 0 < d) (large : 2*3^(4*d) ≤ m) :
    m*d ≤ maximum m := by
  obtain ⟨P,hP,opt⟩ := attained m
  subst m
  rw [max_eq P opt]
  let D := P.filter fun x => contacts {x} P ≤ 4*d
  have short : D.card < 3^(4*d)-1 := degree_limit opt (by omega) (by omega)
  have enough : P.card ≤ 2*(P \ D).card := by
    have v : P.card ≤ (P \ D).card + D.card := card_le_card_sdiff_add_card
    omega
  have point (x) (hx : x ∈ P \ D) : 4*d ≤ contacts {x} P := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact le_of_not_ge (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
  have total : (P \ D).card * (4*d) ≤ 2*UnitAnchors.unitDistNum P := by
    rw [← double]
    have all := (sum_le_sum point).trans (sum_le_sum_of_subset (sdiff_subset (s := P) (t := D)))
    simpa [contacts,Nat.nsmul_eq_mul] using all
  have closer : 2*(P.card*d) ≤ 2*UnitAnchors.unitDistNum P := calc
    _ ≤ 2*(2*(P \ D).card*d) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d enough)
    _ = (P \ D).card * (4*d) := by ring
    _ ≤ _ := total
  change P.card*d ≤ UnitAnchors.unitDistNum P
  omega

open Filter in
theorem eventually (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, maximum (m+1) ≤ maximum m + 2 → atLeast (m+1) k := by
  apply (eventually_ge_atTop (max 8 (2*3^(4*(112*k+1))))).mono
  intro m h inc
  obtain ⟨hm,hl⟩ := max_le_iff.mp h
  apply quantitative hm inc
  intro j hj
  apply lt_of_lt_of_le _ (dense (d := 112*k+1) (by omega) hl)
  rw [mul_comm 112 m,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

end
end GeometryIncrement


theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R2.H1 := by
  intro m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (GeometryIncrement.eventually m)
  apply Filter.eventually_atTop.2
  refine ⟨N + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact hN n (by omega)
