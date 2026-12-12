import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R2
import Mathlib

-- Credit: @Acelogic
namespace SevenCycleSystematicExtraction
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter

abbrev Independent {n : ℕ} (C : Finset (Block n)) :=
  (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n))

def attachWord {n l} (f : Block n → Block l) (x : Block n × Block l) : Block (n+l) :=
  Fin.append x.1 (x.2+f x.1)

def attach {n l} (A : Finset (Block n)) (B : Finset (Block l)) (f : Block n → Block l) :=
  (A ×ˢ B).image (attachWord f)

private theorem attach_injective {n l} (f : Block n → Block l) : Function.Injective (attachWord f) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have hxy : x=y := by
    funext i
    simpa [attachWord] using congrFun h (Fin.castAdd l i)
  subst y
  have huv : u=v := by
    funext i
    have q := congrFun h (Fin.natAdd n i)
    simpa [attachWord] using q
  subst v; rfl

theorem attach_card {n l} (A : Finset (Block n)) (B : Finset (Block l)) (f : Block n → Block l) :
    (attach A B f).card=A.card*B.card := by simp [attach,card_image_of_injective _ (attach_injective f)]

private theorem unshift (a b d : Fin 7) :
    a+d=b+d ∨ (SimpleGraph.cycleGraph 7).Adj (a+d) (b+d) → a=b ∨ (SimpleGraph.cycleGraph 7).Adj a b := by
  simp only [SimpleGraph.cycleGraph_adj',add_left_inj,add_sub_add_right_eq_sub]
  exact id

private theorem add_as_fin : ∀ a b : Letter, (a+b : Letter) = ((a : Fin 7)+(b : Fin 7) : Fin 7) := by
  decide +kernel

theorem attach_independent {n l} {A : Finset (Block n)} {B : Finset (Block l)}
    (hA : Independent A) (hB : Independent B) (f : Block n → Block l) : Independent (attach A B f) := by
  intro w hw z hz ne adj
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨y,v⟩,hy,rfl⟩ := mem_image.mp hz
  have hxy : x=y := by
    by_contra diff
    apply hA (mem_product.mp hx).1 (mem_product.mp hy).1 diff
    exact ⟨diff,fun i => by simpa [attachWord] using adj.2 (Fin.castAdd l i)⟩
  subst y
  have diff : u≠v := fun he => ne (he ▸ rfl)
  apply hB (mem_product.mp hx).2 (mem_product.mp hy).2 diff
  refine ⟨diff,fun i => unshift (u i) (v i) (f x i) ?_⟩
  have h := adj.2 (Fin.natAdd n i)
  simp only [attachWord,Fin.append_right,Pi.add_apply] at h
  rw [add_as_fin (u i) (f x i),add_as_fin (v i) (f x i)] at h
  exact h

/-- Every assignment appears on m designated coordinates of an independent length-n code. -/
def Carries (n m : ℕ) : Prop := ∃ C : Finset (Block n), Independent C ∧
  ∃ sel : Fin m → Fin n, ∀ w : Block m, ∃ x∈C, ∀ i, x (sel i)=w i

private def Reservoir (n m s : ℕ) : Prop := ∃ C : Finset (Block n), Independent C ∧
  ∃ sel : Fin m → Fin n, ∃ label : Block n → Block s, ∀ w : Block m, ∀ g : Block s,
    ∃ x∈C, (∀ i, x (sel i)=w i) ∧ label x=g

private theorem reservoir_carries {n m s} (h : Reservoir n m s) : Carries n m := by
  obtain ⟨C,ind,sel,label,h⟩ := h
  refine ⟨C,ind,sel,fun w => ?_⟩
  obtain ⟨x,hx,matchw,_⟩ := h w 0
  exact ⟨x,hx,matchw⟩

private theorem extend_reservoir {n m s l} (small : s≤l) {B : Finset (Block l)} (ind : Independent B)
    (blockLabel : Block l → Block s) (fetch : ∀ g, ∃ y∈B, blockLabel y=g)
    (old : Reservoir n m s) : Reservoir (n+l) (m+s) s := by
  obtain ⟨A,hA,sel,carry,supply⟩ := old
  let shift (x : Block n) (i : Fin l) : Letter := if hi : i.val<s then carry x ⟨i.val,hi⟩ else 0
  let select := Fin.append (fun i => Fin.castAdd l (sel i)) (fun j : Fin s => Fin.natAdd n (Fin.castLE small j))
  let getLeft (z : Block (n+l)) (i : Fin n) := z (Fin.castAdd l i)
  let getRight (z : Block (n+l)) (i : Fin l) := z (Fin.natAdd n i)
  let label (z : Block (n+l)) := blockLabel (getRight z-shift (getLeft z))
  refine ⟨attach A B shift,attach_independent hA ind _,select,label,?_⟩
  intro w g
  obtain ⟨y,hy,hg⟩ := fetch g
  obtain ⟨x,hx,already,stored⟩ := supply (fun i => w (Fin.castAdd s i))
    (fun j => w (Fin.natAdd m j)-y (Fin.castLE small j))
  refine ⟨attachWord shift (x,y),mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_,?_⟩
  · apply Fin.addCases
    · intro i
      simpa [select,attachWord] using already i
    · intro j
      simp [select,attachWord,shift,stored]
      congr 1
  · have left : getLeft (attachWord shift (x,y))=x := by funext i; simp [getLeft,attachWord]
    have right : getRight (attachWord shift (x,y))=y+shift x := by funext i; simp [getRight,attachWord]
    simpa [label,left,right] using hg

/-- A seed carrying 7^s messages gives k successive arbitrary s-letter blocks
with a single seed block of overhead. The coordinates are actual transmitted letters. -/
theorem systematic_from_seed {l s} {B : Finset (Block l)} (ind : Independent B)
    (small : s≤l) (enough : 7^s≤B.card) (k : ℕ) : Carries ((k+1)*l) (k*s) := by
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α:=Block s) (s:=B) (by simpa [Fintype.card_fun,ZMod.card] using enough)
  let label := Function.invFun (e : Block s → Block l)
  have fetch (g : Block s) : ∃ y∈B, label y=g :=
    ⟨e g,he ⟨g,rfl⟩,Function.leftInverse_invFun e.injective g⟩
  have start : Reservoir l 0 s := by
    refine ⟨B,ind,Fin.elim0,label,fun _ g => ?_⟩
    obtain ⟨y,hy,hg⟩ := fetch g
    exact ⟨y,hy,(fun i => i.elim0),hg⟩
  suffices Reservoir ((k+1)*l) (k*s) s from reservoir_carries this
  induction k with
  | zero => simpa using start
  | succ k ih => simpa only [Nat.succ_mul] using extend_reservoir small ind label fetch ih

private theorem code_power {n} {C : Finset (Block n)} (ind : Independent C) (t : ℕ) :
    ∃ A : Finset (Block (t*n)), Independent A ∧ A.card=C.card^t := by
  induction t with
  | zero =>
    refine ⟨{0},?_,by simp⟩
    intro x hx y hy ne
    exact False.elim (ne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  | succ t ih =>
    obtain ⟨A,hA,size⟩ := ih
    rw [Nat.succ_mul]
    exact ⟨attach A C (fun _ => 0),attach_independent hA ind _,by rw [attach_card,size,pow_succ]⟩

/-- Proposed purely combinatorial obstruction. -/
def NoSystematic53 : Prop := ∀ k : ℕ, 0<k → ¬Carries (86*k) (53*k)

theorem power_bound_of_no_systematic (obs : NoSystematic53) {n} {C : Finset (Block n)}
    (ind : Independent C) : C.card^86≤7^(53*n) := by
  by_contra! bad
  have hn : 0<n := by
    by_contra! hz
    have H := card_le_univ C
    have n0 : n=0 := Nat.eq_zero_of_le_zero hz
    subst n
    simp at H
    simp at bad
    omega
  let W : ℝ := (7:ℝ)^(53*n)
  let D : ℝ := (C.card:ℝ)^86
  have wp : 0<W := by dsimp [W]; positivity
  have up : W<D := by dsimp [W,D]; exact_mod_cast bad
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (7:ℝ) ((one_lt_div wp).mpr up)
  have tp : 0<t := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht
  rw [div_pow] at ht
  have big := (lt_div_iff₀ (pow_pos wp t)).mp ht
  have bigN : 7*(7^(53*n))^t < (C.card^86)^t := by dsimp [W,D] at big; exact_mod_cast big
  let d := n*t
  have dp : 0<d := Nat.mul_pos hn tp
  obtain ⟨A,hA,size⟩ : ∃ A : Finset (Block (86*d)), Independent A ∧ A.card=C.card^(86*t) := by
    have dims : 86*t*n=86*d := by dsimp [d]; ring
    exact (congrArg (fun len => ∃ A : Finset (Block len), Independent A ∧ A.card=C.card^(86*t)) dims).mp
      (code_power ind (86*t))
  have enough : 7^(53*d+1)≤A.card := by
    rw [size,pow_succ]
    simp only [←pow_mul] at bigN
    simpa [d,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bigN.le
  have sy := systematic_from_seed hA (s:=53*d+1) (by omega) enough (53*d)
  apply obs ((53*d+1)*d) (Nat.mul_pos (by omega) dp)
  convert sy using 1 <;> ring

def LetterNear (a b : Letter) : Prop := a=b ∨ (SimpleGraph.cycleGraph 7).Adj a b
def Near {n} (u v : Block n) : Prop := ∀ i, LetterNear (u i) (v i)

/-- The transmitted symbols are the input assignment and the values of the check functions. -/
def Systematic {I J : Type*} (F : (I → Letter) → J → Letter) : Prop :=
  ∀ x y, (∀ i, LetterNear (x i) (y i)) → (∀ j, LetterNear (F x j) (F y j)) → x=y

theorem carries_iff_systematic {m r : ℕ} : Carries (m+r) m ↔ ∃ F : Block m → Block r, Systematic F := by
  constructor
  · rintro ⟨C,ind,sel,onto⟩
    choose word hw reads using onto
    have inj : Function.Injective sel := by
      intro i j he
      by_contra diff
      let w (t : Fin m) : Letter := if t=i then 0 else 1
      have eq : w i=w j := (reads w i).symm.trans ((congrArg (word w) he).trans (reads w j))
      have rev : j≠i := fun h => diff h.symm
      have bad : (0:Letter)=1 := by simpa [w,rev] using eq
      exact (by decide +kernel : (0:Fin 7)≠1) bad
    let used := univ.image sel
    let T := {i : Fin (m+r) // i∉used}
    have ct : Fintype.card T=r := by
      rw [show Fintype.card T=Fintype.card (Fin (m+r)) - Fintype.card {i // i∈used} from
        Fintype.card_subtype_compl (fun i => i∈used)]
      rw [Fintype.card_coe,show used.card=m by simp [used,card_image_of_injective _ inj]]
      simp
    let rest : Fin r ≃ T := (Fintype.equivFinOfCardEq ct).symm
    let F (x : Block m) (i : Fin r) := word x (rest i).val
    refine ⟨F,?_⟩
    intro x y nearData nearChecks
    have eq : word x=word y := by
      by_contra diff
      apply ind (hw x) (hw y) diff
      refine ⟨diff,fun i => ?_⟩
      change LetterNear (word x i) (word y i)
      by_cases hi : i∈used
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        simpa only [reads] using nearData j
      · have h := nearChecks (rest.symm ⟨i,hi⟩)
        simpa [F] using h
    funext i
    exact (reads x i).symm.trans ((congrFun eq (sel i)).trans (reads y i))
  · rintro ⟨F,code⟩
    let enc (x : Block m) := Fin.append x (F x)
    let C := univ.image enc
    have ind : Independent C := by
      intro u hu v hv ne adj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      have coord : Near (enc x) (enc y) := adj.2
      apply ne
      apply congrArg enc
      apply code x y
      · intro i; simpa [enc] using coord (Fin.castAdd r i)
      · intro i; simpa [enc] using coord (Fin.natAdd m i)
    exact ⟨C,ind,Fin.castAdd r,fun w => ⟨enc w,mem_image_of_mem enc (mem_univ _),fun i => by simp [enc]⟩⟩

theorem no_systematic_iff : NoSystematic53 ↔
    ∀ k : ℕ, 0<k → ∀ F : Block (53*k) → Block (33*k), ¬Systematic F := by
  constructor
  · intro h k hk F code
    apply h k hk
    rw [show 86*k=53*k+33*k by omega]
    exact carries_iff_systematic.mpr ⟨F,code⟩
  · intro h k hk c
    rw [show 86*k=53*k+33*k by omega] at c
    obtain ⟨F,code⟩ := carries_iff_systematic.mp c
    exact h k hk F code

end
end SevenCycleSystematicExtraction

open SevenCycleSystematicExtraction in
theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R2.H1 := by
  intro n C ind large
  by_contra absent
  apply (not_lt_of_ge (power_bound_of_no_systematic (C:=C) (no_systematic_iff.mpr ?_) ind)) large
  intro k hk F code
  exact absent ⟨k, hk, F, code⟩
