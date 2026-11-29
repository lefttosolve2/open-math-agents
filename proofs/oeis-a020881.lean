import OMAStatements.S_oeis_a020881
/- Colin Barker (conjectures), J. P. McSorley (graph enumeration), Sean A. Irvine (enumerator), OEIS A020881. Statement: kaceymon, PR 53881. -/

namespace MobiusBridge
open SimpleGraph
abbrev V (n : ℕ) := ZMod (2*n)
variable {n : ℕ}
private theorem doubleR : (n : V n) + n = 0 := by
  simpa [two_mul] using ZMod.natCast_self (2*n)
private theorem steps (hn : 2 ≤ n) : (1 : V n) ≠ 0 ∧ (n : V n) ≠ 0 ∧ (2 : V n) ≠ 0 ∧ (n : V n) ≠ 1 ∧ (n : V n) + 1 ≠ 0 := by
  have h (i j : ℕ) (hi : i < 2*n) (hj : j < 2*n) (hh : i ≠ j) : (i : V n) ≠ (j : V n) := by
    simpa [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hh
  exact ⟨by simpa using h 1 0 (by omega) (by omega) (by omega), by simpa using h n 0 (by omega) (by omega) (by omega), by simpa using h 2 0 (by omega) (by omega) (by omega), by simpa using h n 1 (by omega) (by omega) (by omega), by simpa using h (n+1) 0 (by omega) (by omega) (by omega)⟩
structure Labels (n : ℕ) where
  rail : V n → Prop
  rung : V n → Prop
  twist : ∀ x, rung (x+n) ↔ rung x
abbrev G (n : ℕ) : SimpleGraph (V n) := circulantGraph {1,(n:V n)}
private def enc (H : SimpleGraph (V n)) : Labels n where
  rail x := H.Adj x (x+1)
  rung x := H.Adj x (x+n)
  twist x := by rw [add_assoc,doubleR,add_zero]; exact H.adj_comm _ _
private def dec (hn : 2 ≤ n) (b : Labels n) : SimpleGraph (V n) where
  Adj x y := (y=x+1 ∧ b.rail x) ∨ (x=y+1 ∧ b.rail y) ∨ (y=x+n ∧ b.rung x)
  symm := by
    constructor
    intro x y h; rcases h with h|h|⟨rfl,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by rw [add_assoc,doubleR,add_zero],(b.twist x).mpr h⟩)
  loopless := ⟨by intro x; have := steps hn; simp_all⟩
private theorem adj_iff {x y : V n} (hn : 2 ≤ n) : (G n).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y=x+n := by
  have h := steps hn
  have d := doubleR (n:=n)
  simp only [G,circulantGraph_adj,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro ⟨_,h'⟩; rcases h' with ((h'|h')|(h'|h')) <;> grind
  · intro h'; rcases h' with h'|h'|h' <;> grind
private theorem dec_le (hn : 2 ≤ n) (b : Labels n) : dec hn b ≤ G n := by
  intro x y h; apply (adj_iff hn).mpr; rcases h with h|h|h <;> tauto
private theorem leftInv (hn : 2 ≤ n) (H : SimpleGraph (V n)) (hle : H ≤ G n) : dec hn (enc H) = H := by
  ext x y
  change ((y=x+1 ∧ H.Adj x (x+1)) ∨ (x=y+1 ∧ H.Adj y (y+1)) ∨ (y=x+n ∧ H.Adj x (x+n))) ↔ _
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩); exact h; exact h.symm; exact h
  · intro h; rcases (adj_iff hn).mp (hle h) with h'|h'|h' <;> grind [SimpleGraph.adj_comm]
private theorem rightInv (hn : 2 ≤ n) (b : Labels n) : enc (dec hn b) = b := by
  have h := steps hn
  have d := doubleR (n:=n)
  cases b with | mk r t ht =>
    unfold enc
    congr 1 <;> funext x <;> apply propext
    · change ((x+1=x+1 ∧ _) ∨ (x=(x+1)+1 ∧ _) ∨ (x+1=x+n ∧ _)) ↔ _
      grind
    · change ((x+n=x+1 ∧ _) ∨ (x=(x+n)+1 ∧ _) ∨ (x+n=x+n ∧ _)) ↔ _
      grind
def graphEquiv (hn : 2 ≤ n) : {H : SimpleGraph (V n) // H ≤ G n} ≃ Labels n where
  toFun H := enc H.val
  invFun b := ⟨dec hn b,dec_le hn b⟩
  left_inv H := Subtype.ext (leftInv hn H.val H.property)
  right_inv := rightInv hn
private def Ok (b : Labels n) (x : V n) : Prop :=
  (b.rail (x-1) ∨ b.rail x ∨ b.rung x) ∧ ¬(b.rail (x-1) ∧ b.rail x ∧ b.rung x)
private theorem ok_iff (hn : 2 ≤ n) (b : Labels n) (x : V n) :
    Ok b x ↔ 1 ≤ ((dec hn b).neighborSet x).ncard ∧ ((dec hn b).neighborSet x).ncard ≤ 2 := by
  classical
  have h := steps hn
  have d : (x-1 : V n) ≠ x+1 := by
    intro eq; apply h.2.2.1; linear_combination -eq
  have e : (x-1 : V n) ≠ x+n := by grind
  have f : (x+1 : V n) ≠ x+n := by grind
  let a : Set (V n) := if b.rail (x-1) then {x-1} else ∅
  let c : Set (V n) := if b.rail x then {x+1} else ∅
  let t : Set (V n) := if b.rung x then {x+n} else ∅
  have hh : (dec hn b).neighborSet x = a ∪ c ∪ t := by
    ext y; change ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)) ↔ _
    simp only [a,c,t,Set.mem_union]; split_ifs <;> simp_all <;> grind
  rw [hh]; unfold Ok a c t
  split_ifs <;> simp_all [Set.union_assoc,Set.union_comm]
def restrictedEquiv (hn : 2 ≤ n) :
    {H : SimpleGraph (V n) // H ≤ G n ∧ ∀ x, 1 ≤ (H.neighborSet x).ncard ∧ (H.neighborSet x).ncard ≤ 2} ≃ {b : Labels n // ∀ x, Ok b x} where
  toFun H := ⟨enc H.val,fun x => (ok_iff hn _ x).mpr (by rw [leftInv hn _ H.property.1]; exact H.property.2 x)⟩
  invFun b := ⟨dec hn b.val,dec_le hn _,fun x => (ok_iff hn _ x).mp (b.property x)⟩
  left_inv H := Subtype.ext (leftInv hn H.val H.property.1)
  right_inv b := Subtype.ext (rightInv hn b.val)

end MobiusBridge

namespace MobiusWalk
abbrev State := Bool × Bool
def good (i o r : Bool) : Prop := ¬(i=o ∧ o=r)
instance (i o r : Bool) : Decidable (good i o r) := by unfold good; infer_instance
abbrev Choice (a b : State) := {r : Bool // good a.1 b.1 r ∧ good a.2 b.2 r}
def mat : Matrix State State ℤ := fun a b => Fintype.card (Choice a b)
def Walk : ℕ → State → State → Type
  | 0,a,b => PLift (a=b)
  | n+1,a,b => Σ c : State, Walk n a c × Choice c b
noncomputable instance fi (n : ℕ) (a b : State) : Fintype (Walk n a b) := by
  induction n generalizing a b with
  | zero => unfold Walk; infer_instance
  | succ n ih => unfold Walk; infer_instance
theorem count (n : ℕ) (a b : State) : (Fintype.card (Walk n a b) : ℤ) = (mat^n) a b := by
  induction n generalizing a b with
  | zero =>
    classical
    by_cases h : a=b
    · let : Unique (PLift (a=b)) := ⟨⟨⟨h⟩⟩,fun _ => Subsingleton.elim _ _⟩
      simp [Walk,h]; exact Fintype.card_unique
    · let : IsEmpty (PLift (a=b)) := ⟨fun p => h p.down⟩
      simp [Walk,h]; exact Fintype.card_eq_zero
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    change (Fintype.card (Σ c : State, Walk n a c × Choice c b) : ℤ) = _
    simp [Fintype.card_sigma,Fintype.card_prod,ih,mat]

def traceTw (B : Matrix State State ℤ) := ∑ a, B a a.swap
private theorem poly : mat^4 = 2 • mat^3 + 11 • mat^2 + 4 • mat - 4 • (1 : Matrix State State ℤ) := by
  decide +kernel
private theorem initial : traceTw (mat^2) = 18 ∧ traceTw (mat^3) = 102 ∧ traceTw (mat^4) = 418 ∧ traceTw (mat^5) = 2006 := by
  decide +kernel
private theorem powerRec (k : ℕ) : mat^(k+4) = 2 • mat^(k+3) + 11 • mat^(k+2) + 4 • mat^(k+1) - 4 • mat^k := by
  calc mat^(k+4) = mat^k * mat^4 := pow_add _ _ _
       _ = _ := by rw [poly]; simp only [mul_sub,mul_add,Matrix.mul_smul,mul_one,← pow_add]; rw [pow_succ mat k]
private theorem traceRec (k : ℕ) : traceTw (mat^(k+4)) = 2 * traceTw (mat^(k+3)) + 11 * traceTw (mat^(k+2)) + 4 * traceTw (mat^(k+1)) - 4 * traceTw (mat^k) := by
  rw [powerRec]; simp only [traceTw,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]; simp only [nsmul_eq_mul]; norm_num

@[ext] structure Line (n : ℕ) (a b : State) where
  st : Fin (n+1) → State
  ru : Fin n → Bool
  first : st 0 = a
  last : st (Fin.last n) = b
  valid : ∀ i, good (st i.castSucc).1 (st i.succ).1 (ru i) ∧ good (st i.castSucc).2 (st i.succ).2 (ru i)
private def chop {a b : State} {n : ℕ} (l : Line (n+1) a b) : Σ c, Line n a c × Choice c b :=
  ⟨l.st (Fin.last n).castSucc, ⟨fun i => l.st i.castSucc, fun i => l.ru i.castSucc,l.first,rfl,fun i => l.valid i.castSucc⟩,
   ⟨l.ru (Fin.last n), by have h := l.valid (Fin.last n); simpa [←l.last] using h⟩⟩
private def glue {a b : State} {n : ℕ} (q : Σ c, Line n a c × Choice c b) : Line (n+1) a b where
  st := Fin.lastCases b q.2.1.st
  ru := Fin.lastCases q.2.2.val q.2.1.ru
  first := by rw [←Fin.castSucc_zero,Fin.lastCases_castSucc,q.2.1.first]
  last := by simp
  valid i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [q.2.1.last] using q.2.2.property
    · simpa [←Fin.castSucc_succ] using q.2.1.valid j
private theorem pack_ext {a b : State} {n : ℕ} (q q' : Σ c, Line n a c × Choice c b)
    (hs : q.2.1.st = q'.2.1.st) (hr : q.2.1.ru = q'.2.1.ru) (ht : q.2.2.val = q'.2.2.val) : q=q' := by
  rcases q with ⟨c,l,t⟩; rcases q' with ⟨c',l',t'⟩
  change l.st = l'.st at hs; change l.ru = l'.ru at hr
  have h : c=c' := by rw [←l.last,←l'.last,hs]
  subst c'; have hl : l=l' := Line.ext hs hr
  subst l'; have ht' : t=t' := Subtype.ext ht; subst t'; rfl
private def lineSucc {n : ℕ} {a b : State} : Line (n+1) a b ≃ Σ c, Line n a c × Choice c b where
  toFun := chop
  invFun := glue
  left_inv l := by
    apply Line.ext <;> funext i <;> induction i using Fin.lastCases <;> simp [glue,chop,l.last]
  right_inv q := by
    apply pack_ext <;> simp [chop,glue]
private def lineZero {a b : State} : Line 0 a b ≃ PLift (a=b) where
  toFun l := ⟨l.first.symm.trans l.last⟩
  invFun p := ⟨fun _ => a,Fin.elim0,rfl,p.down,fun i => i.elim0⟩
  left_inv l := by
    apply Line.ext <;> funext i
    · fin_cases i; exact l.first.symm
    · exact i.elim0
  right_inv _ := Subsingleton.elim _ _
def lineWalk (n : ℕ) (a b : State) : Line n a b ≃ Walk n a b := by
  induction n generalizing a b with
  | zero => exact lineZero
  | succ n ih => exact lineSucc.trans (Equiv.sigmaCongrRight fun c => (ih a c).prodCongr (Equiv.refl _))

end MobiusWalk
namespace Join
open MobiusBridge MobiusWalk
variable {n : ℕ}
private theorem cover (hn : 2 ≤ n) (x : V n) : ∃ i : Fin n, x=(i.val:V n) ∨ x=(i.val:V n)+n := by
  let : NeZero (2*n) := ⟨by omega⟩
  have hh := ZMod.val_lt x
  by_cases h : x.val < n
  · exact ⟨⟨x.val,h⟩,Or.inl (ZMod.natCast_zmod_val x).symm⟩
  · refine ⟨⟨x.val-n,by omega⟩,Or.inr ?_⟩
    change x = ((x.val-n : ℕ):V n)+n
    rw [←Nat.cast_add,Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]
private def unfoldBits (hn : 2 ≤ n) (f : Fin n → State) (x : V n) : Bool :=
  haveI : NeZero (2*n) := ⟨by omega⟩
  if h : x.val < n then (f ⟨x.val,h⟩).1 else (f ⟨x.val-n,by have := ZMod.val_lt x; omega⟩).2
private theorem low (hn : 2 ≤ n) (f : Fin n → State) (i : Fin n) : unfoldBits hn f i.val = (f i).1 := by
  simp [unfoldBits,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < 2*n by omega),i.isLt]
private theorem high (hn : 2 ≤ n) (f : Fin n → State) (i : Fin n) : unfoldBits hn f ((i.val:V n)+n) = (f i).2 := by
  have hv : ((i.val:V n)+n).val = i.val+n := by rw [←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  simp [unfoldBits,hv]
private def atPair (f : V n → Bool) (i : ℕ) : State := (f i, f ((i:V n)+n))
private theorem seam (f : V n → Bool) : atPair f n = (atPair f 0).swap := by
  simp [atPair,MobiusBridge.doubleR]
private theorem evalPair (hn : 2 ≤ n) (f : Fin (n+1) → State) (h : f (Fin.last n) = (f 0).swap) (i : Fin (n+1)) : atPair (unfoldBits hn (fun j => f j.castSucc)) i.val = f i := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.val_last,seam,h]; congr 1
    let j : Fin n := ⟨0,by omega⟩
    change (unfoldBits hn _ j.val, unfoldBits hn _ ((j.val:V n)+n)) = _
    rw [low,high]; rfl
  | cast i => simp [atPair,low,high]
private def duplicate (hn : 2 ≤ n) (f : Fin n → Bool) := unfoldBits hn (fun i => (f i,f i))
private theorem duplicate_shift (hn : 2 ≤ n) (f : Fin n → Bool) (x : V n) : duplicate hn f (x+n) = duplicate hn f x := by
  obtain ⟨i,hi|hi⟩ := cover hn x <;> subst x <;> simp [duplicate,low,high,add_assoc,MobiusBridge.doubleR]
private def back (hn : 2 ≤ n) {a : State} (l : Line n a a.swap) : Labels n where
  rail x := unfoldBits hn (fun i => l.st i.castSucc) x
  rung x := duplicate hn l.ru (x-1)
  twist x := by rw [show x+n-1 = (x-1)+n by ring,duplicate_shift]
private noncomputable def railB (b : Labels n) (x : V n) : Bool := by classical exact decide (b.rail x)
private noncomputable def rungB (b : Labels n) (x : V n) : Bool := by classical exact decide (b.rung x)
private theorem sat (b : Labels n) (x : V n) : MobiusBridge.Ok b (x+1) ↔ good (railB b x) (railB b (x+1)) (rungB b (x+1)) := by
  classical
  simp only [MobiusBridge.Ok,add_sub_cancel_right,railB,rungB,good]
  by_cases h : b.rail x <;> by_cases j : b.rail (x+1) <;> by_cases k : b.rung (x+1) <;> simp [h,j,k]
private theorem rungB_shift (b : Labels n) (x : V n) : rungB b (x+n) = rungB b x := by
  classical
  simp [rungB,b.twist]
private noncomputable def forth (b : Labels n) (h : ∀ x, MobiusBridge.Ok b x) : Σ a : State, Line n a a.swap :=
  ⟨atPair (railB b) 0, ⟨fun i => atPair (railB b) i.val, fun i => rungB b ((i.val:V n)+1), rfl,seam _,by
    intro i
    have h₁ := (sat b (i.val:V n)).mp (h _)
    have h₂ := (sat b ((i.val:V n)+n)).mp (h _)
    rw [add_right_comm (i.val:V n) n 1, rungB_shift] at h₂
    simpa [atPair] using And.intro h₁ h₂⟩⟩
private theorem recover (hn : 2 ≤ n) {a : State} (l : Line n a a.swap) (i : Fin (n+1)) :
    atPair (railB (back hn l)) i.val = l.st i := by
  classical
  have hb : railB (back hn l) = unfoldBits hn (fun j => l.st j.castSucc) := by funext x; apply Bool.eq_iff_iff.mpr; unfold railB; exact decide_eq_true_iff
  rw [hb]; exact evalPair hn _ (l.last.trans (congrArg Prod.swap l.first.symm)) i
private theorem ruBack (hn : 2 ≤ n) {a : State} (l : Line n a a.swap) (i : Fin n) :
    rungB (back hn l) ((i.val:V n)+1) = l.ru i := by simp [rungB,back,duplicate,low]
private theorem backValid (hn : 2 ≤ n) {a : State} (l : Line n a a.swap) (x : V n) : MobiusBridge.Ok (back hn l) x := by
  let b := back hn l
  obtain ⟨i,h|h⟩ := cover hn (x-1) <;> have e := l.valid i <;> rw [←recover hn l i.castSucc,←recover hn l i.succ,←ruBack hn l i] at e
  · have hx : x=(i.val:V n)+1 := by linear_combination h
    rw [hx,sat]; simpa [atPair,b] using e.1
  · have hx : x=((i.val:V n)+n)+1 := by linear_combination h
    rw [hx,sat]; rw [add_right_comm (i.val:V n) n 1,rungB_shift]; simpa [atPair,b] using e.2
private theorem twisted_ext {p q : Σ a : State, Line n a a.swap} (hs : p.2.st = q.2.st) (hr : p.2.ru = q.2.ru) : p=q := by
  rcases p with ⟨a,l⟩; rcases q with ⟨c,m⟩
  change l.st=m.st at hs; change l.ru=m.ru at hr
  have ha : a=c := by rw [←l.first,←m.first,hs]
  subst c; rw [Line.ext hs hr]
private noncomputable def twistEquiv (hn : 2 ≤ n) : {b : Labels n // ∀ x, MobiusBridge.Ok b x} ≃ Σ a : State, Line n a a.swap where
  toFun b := forth b.val b.property
  invFun q := ⟨back hn q.2,backValid hn q.2⟩
  right_inv q := twisted_ext (funext (recover hn q.2)) (funext (ruBack hn q.2))
  left_inv b := by
    classical
    apply Subtype.ext
    rcases b with ⟨b,h⟩
    have hr : (back hn (forth b h).2).rail = b.rail := by
      funext x; apply propext; obtain ⟨i,e|e⟩ := cover hn x <;> subst x <;> simp [back,low,high,forth,atPair,railB]
    have ht : (back hn (forth b h).2).rung = b.rung := by
      funext x; apply propext; obtain ⟨i,e|e⟩ := cover hn (x-1)
      · have ex : x=(i.val:V n)+1 := by linear_combination e
        rw [ex]; simp [back,duplicate,low,forth,rungB]
      · have ex : x=((i.val:V n)+1)+n := by linear_combination e
        rw [ex,(back hn (forth b h).2).twist,b.twist]; simp [back,duplicate,low,forth,rungB]
    obtain ⟨r,t,w⟩ := b
    change back hn _ = _
    generalize back hn (forth _ h).2 = m at hr ht ⊢
    cases m; congr

end Join
namespace OMA.S_oeis_a020881
open MobiusWalk MobiusBridge PowerSeries
private theorem enum (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = traceTw (mat^n) := by
  classical
  let e := ((restrictedEquiv hn).trans (Join.twistEquiv hn)).trans (Equiv.sigmaCongrRight (fun s => lineWalk n s s.swap))
  unfold a Set.ncard
  change (Nat.card _ : ℤ) = _
  have hc : a n = Nat.card (Σ s : State, Walk n s s.swap) := Nat.card_congr e
  change (a n : ℤ) = _
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]; simp [traceTw,count]
private theorem graphRec (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 2 * a (n-1) + 11 * a (n-2) + 4 * a (n-3) - 4 * a (n-4) := by
  simp only [enum _ (show 2 ≤ n by omega), enum _ (show 2 ≤ n-1 by omega),enum _ (show 2 ≤ n-2 by omega),enum _ (show 2 ≤ n-3 by omega),enum _ (show 2 ≤ n-4 by omega)]
  simpa only [show n-4+1=n-3 by omega, show n-4+2=n-2 by omega, show n-4+3=n-1 by omega, show n-4+4=n by omega] using traceRec (n-4)
private theorem solved : type_of% @main := by
  refine ⟨?_,graphRec⟩
  have init := MobiusWalk.initial
  have h2 : a 2 = 18 := by have := (enum 2 (by decide)).trans init.1; omega
  have h3 : a 3 = 102 := by have := (enum 3 (by decide)).trans init.2.1; omega
  have h4 : a 4 = 418 := by have := (enum 4 (by decide)).trans init.2.2.1; omega
  have h5 : a 5 = 2006 := by have := (enum 5 (by decide)).trans init.2.2.2; omega
  have den : A * ((1+X)*(1+2*X)*(1-5*X+2*X^2)) = A - 2 • (A*X^1) - 11 • (A*X^2) - 4 • (A*X^3) + 4 • (A*X^4) := by simp only [nsmul_eq_mul]; ring
  have num : (2*X^2*(9+33*X+8*X^2-12*X^3) : PowerSeries ℚ) = 18 • X^2 + 66 • X^3 + 16 • X^4 - 24 • X^5 := by simp only [nsmul_eq_mul]; ring
  rw [den,num]; ext n
  simp only [map_sub,map_add,map_nsmul,coeff_mul_X_pow',coeff_X_pow,A,coeff_mk]; simp only [nsmul_eq_mul]
  by_cases hn : 5 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n-1 by omega),if_pos (show 2 ≤ n by omega), if_pos (show 2 ≤ n-2 by omega),if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n-3 by omega),if_pos (show 4 ≤ n by omega), if_pos (show 2 ≤ n-4 by omega),if_neg (show n ≠ 2 by omega),if_neg (show n ≠ 3 by omega),if_neg (show n ≠ 4 by omega),if_neg (show n ≠ 5 by omega)]; push_cast
    have hh : (a n : ℚ) = 2 * a (n-1) + 11*a (n-2) + 4*a (n-3) - 4*a (n-4) := by exact_mod_cast graphRec n hn
    linarith
  · have : n ≤ 5 := by omega
    interval_cases n <;> norm_num [h2,h3,h4,h5]

end OMA.S_oeis_a020881

theorem OMA.solution : type_of% @OMA.S_oeis_a020881.main := OMA.S_oeis_a020881.solved
