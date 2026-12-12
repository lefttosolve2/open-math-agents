import OMAReductions.R_oeis_a358339_R1
import Mathlib

/-!
# The free rook rank in a mate in one

OEIS A358339 records closed formulas for both the zero-ply and one-ply
counts. We prove their ratio on the registered board, for all n ≥ 3.
Fix a mating edge as the bottom rank. The zero-ply classification from
@mbilenko03's R1 reduction puts the white king on rank 2. A legal
predecessor must move the rook, and its original rank may be chosen
freely from 1 through n−1. Only identity and horizontal reflection
preserve this orientation, so the height is well-defined on D4 orbits.

https://oeis.org/A358339
https://github.com/lefttosolve2/open-math-agents/pull/193858
-/

/-! The first ply and the action of board symmetries on white moves. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
abbrev Sq := ℤ × ℤ

theorem end_legal {n : ℕ} {p : Pos} {w r : Sq} (h : Legal n p)
    (m : WMove n p.wk p.wr p.bk w r) : Legal n ⟨w,r,p.bk,false⟩ := by
  obtain ⟨wk,wr,bk,kw,rb,kb,sep,_⟩ := h
  rcases m with ⟨rfl,on,_,a,b,c⟩ | ⟨rfl,on,a,b,_⟩
  · exact legal_btm on wr bk a rb b c
  · exact legal_btm wk on bk a.symm b kb sep

theorem one {n : ℕ} {p : Pos} : HasDTM n 1 p ↔ Legal n p ∧ p.wtm = true ∧
    ∃ w r, WMove n p.wk p.wr p.bk w r ∧ HasDTM n 0 ⟨w,r,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg,m,_⟩
    change MateIn n 1 p at m
    cases turn : p.wtm with
    | false =>
      simp only [MateIn,turn,Bool.false_eq_true,ite_false] at m
      obtain ⟨b,mv,_⟩ := m.1
      exact False.elim ((m.2 b mv).2.1 trivial)
    | true =>
      change (if p.wtm then _ else _) at m
      rw [if_pos turn] at m
      obtain ⟨w,r,mv,mate⟩ := m
      exact ⟨leg,rfl,w,r,mv,(hasDTM_zero_iff _ _).mpr ⟨end_legal leg mv,mate⟩⟩
  · rintro ⟨leg,turn,w,r,mv,mate⟩
    refine ⟨leg,?_,?_⟩
    · change MateIn n 1 p
      simp only [MateIn,turn,ite_true]
      exact ⟨w,r,mv,((hasDTM_zero_iff _ _).mp mate).2⟩
    · intro j hj
      by_contra! no
      have z : j=0 := by omega
      subst j
      exact ((mateIn_zero_iff _ _).mp hj).1 turn

private theorem same_ray {q d e : Sq} {k l : ℕ}
    (hd : d∈dirs) (he : e∈dirs) (hk : 1≤k) (hl : 1≤l)
    (eq : (q.1+(k:ℤ)*d.1,q.2+(k:ℤ)*d.2)=(q.1+(l:ℤ)*e.1,q.2+(l:ℤ)*e.2)) :
    d=e ∧ k=l := by
  have directions {v : Sq} (h : v∈dirs) : v=(1,0) ∨ v=(-1,0) ∨ v=(0,1) ∨ v=(0,-1) := by
    simpa [dirs] using h
  rcases directions hd with rfl|rfl|rfl|rfl <;>
    rcases directions he with rfl|rfl|rfl|rfl <;>
    simp at eq ⊢ <;> omega

theorem two_blocks {w b q s : Sq} : Slide (fun x => x=w ∨ x=b) q s ↔
    Attacked w q s ∧ Attacked b q s := by
  constructor
  · rintro ⟨d,hd,k,hk,eq,gap⟩
    exact ⟨⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inl h)⟩,
      ⟨d,hd,k,hk,eq,fun j h1 h2 h => gap j h1 h2 (Or.inr h)⟩⟩
  · rintro ⟨⟨d,hd,k,hk,eq,g1⟩,⟨e,he,l,hl,eq',g2⟩⟩
    obtain ⟨rfl,rfl⟩ := same_ray hd he hk hl (eq.symm.trans eq')
    exact ⟨_,he,_,hl,eq',fun j a z => not_or.mpr ⟨g1 j a z,g2 j a z⟩⟩

theorem move_d4 (n : ℕ) (i : Fin 8) (wk wr bk w r : Sq) :
    WMove n wk wr bk w r ↔ WMove n (d4Apply n i wk) (d4Apply n i wr)
      (d4Apply n i bk) (d4Apply n i w) (d4Apply n i r) := by
  simp only [WMove,two_blocks,ne_eq,(d4_inj n i).eq_iff,onBoard_d4,←attacked_d4_iff]
  simp only [kadj_d4]

end RookOne

/-! The free choice of the rook's starting rank after normalizing the mating edge. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1
structure Bottom (n : ℕ) (q : Pos) : Prop where
  mate : HasDTM n 0 q
  rook : q.wr.2 = 0
  black : q.bk.2 = 0

def raised (q : Pos) (z : ℤ) : Pos := ⟨q.wk,(q.wr.1,z),q.bk,true⟩

theorem normalize {n : ℕ} {q : Pos} (mq : HasDTM n 0 q) :
    ∃ i : Fin 8, Bottom n (mapPos n i q) := by
  rcases mate_on_edge mq with ⟨rw',hb|hb⟩ | ⟨rw',hb|hb⟩
  · exact ⟨0,(hasDTM_zero_mapPos n 0 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨2,(hasDTM_zero_mapPos n 2 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩
  · exact ⟨4,(hasDTM_zero_mapPos n 4 q).mp mq,by simpa [mapPos,d4Apply] using rw'.trans hb,by simpa [mapPos,d4Apply] using hb⟩
  · exact ⟨6,(hasDTM_zero_mapPos n 6 q).mp mq,by simp [mapPos,d4Apply,rw',hb],by simp [mapPos,d4Apply,hb]⟩

private theorem row_threat {wk wr bk : Sq} (row : wr.2=bk.2) (away : wk.2≠wr.2) (ne : wr≠bk) :
    Attacked wk wr bk := by
  have nx : wr.1≠bk.1 := fun h => ne (Prod.ext h row)
  rcases lt_or_gt_of_ne nx with lt|gt
  · exact attacked_row_right row lt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e
  · exact attacked_row_left row gt fun _ _ _ h => by have e := congrArg Prod.snd h; exact away e

theorem raised_mate {n : ℕ} {q : Pos} (hn : 3≤n) (bottom : Bottom n q)
    {z : ℤ} (lo : 0<z) (hi : z<n) : HasDTM n 1 (raised q z) := by
  obtain ⟨ky,near,far,_⟩ := bottom_shape hn bottom.mate bottom.rook bottom.black
  obtain ⟨qw,qr,qb,kw,_,kb,apart,_⟩ := bottom.mate.1
  have rb : q.wr.1≠q.bk.1 := by intro h; simp [h] at far
  have rk : q.wr.1≠q.wk.1 := by intro h; rw [h] at far; omega
  have qrx := ((onBoard_cast _ _).mp qr)
  have on : OnBoard n (q.wr.1,z) := (onBoard_cast _ _).mpr ⟨qrx.1,qrx.2.1,lo.le,hi⟩
  have wt : q.wtm=false := Bool.eq_false_iff.mpr (((mateIn_zero_iff _ _).mp bottom.mate.2.1).1)
  apply one.mpr
  refine ⟨⟨qw,on,qb,fun h => by have e := congrArg Prod.fst h; exact rk e.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,
        kb,apart,fun _ => not_attacked_skew rb (by change z≠q.bk.2; rw [bottom.black]; omega)⟩,
      rfl,q.wk,q.wr,Or.inr ⟨rfl,qr,kw.symm,fun h => by have e := congrArg Prod.fst h; exact rb e,?_⟩,?_⟩
  · apply two_blocks.mpr
    have down : q.wr.2<z := bottom.rook ▸ lo
    exact ⟨attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rk e.symm),
      attacked_col_down rfl down (fun _ _ _ h => by have e := congrArg Prod.fst h; exact rb e.symm)⟩
  · have e : (⟨q.wk,q.wr,q.bk,false⟩ : Pos)=q := pos_ext rfl rfl rfl wt.symm
    exact e.symm ▸ bottom.mate

theorem origin {n : ℕ} {q p : Pos} (hn : 3≤n) (bot : Bottom n q)
    (leg : Legal n p) (turn : p.wtm=true) (bk : q.bk=p.bk)
    (mv : WMove n p.wk p.wr p.bk q.wk q.wr) :
    0<p.wr.2 ∧ p.wr.2<n ∧ p=raised q p.wr.2 := by
  obtain ⟨ky,_,_,_⟩ := bottom_shape hn bot.mate bot.rook bot.black
  obtain ⟨_,rr,_,_,rb,_,_,safe⟩ := leg
  have bounds := (onBoard_cast _ _).mp rr
  have black : p.bk.2=0 := bk ▸ bot.black
  rcases mv with ⟨hold,_,adj,_,_,_⟩ | ⟨hold,_,_,_,slide⟩
  · have ydiff := ((kadj_iff _ _).mp adj).2.2
    have zero : p.wr.2=0 := hold ▸ bot.rook
    exact False.elim <| safe turn (row_threat (zero.trans black.symm) (by rw [abs_le] at ydiff; omega) rb)
  · have pos : 0<p.wr.2 := by
      by_contra! h
      have zero : p.wr.2=0 := by omega
      apply safe turn
      apply row_threat (zero.trans black.symm) _ rb
      rw [←hold,ky,zero]; decide
    have col : p.wr.1=q.wr.1 := by
      rcases attacked_aligned (two_blocks.mp slide).1 with same|same
      · exact same
      · have := bot.rook; omega
    exact ⟨pos,bounds.2.2.2,pos_ext hold.symm (Prod.ext col rfl) bk.symm turn⟩

end RookOne

/-! Orbit invariance and recovery of the terminal position and starting rank. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

theorem image_of_orbit {n : ℕ} {p q : Pos} (eq : orbit n p=orbit n q) :
    ∃ i : Fin 8, mapPos n i p=q := by
  have mem : q∈orbit n q := equivPos_refl n q
  rwa [←eq] at mem

private theorem orientation {n : ℕ} {q s : Pos} (hn : 3≤n) (a : Bottom n q) (b : Bottom n s)
    {i : Fin 8} (wk : d4Apply n i q.wk=s.wk) (bk : d4Apply n i q.bk=s.bk) :
    i=0 ∨ i=1 := by
  obtain ⟨ky,near,_,_⟩ := bottom_shape hn a.mate a.rook a.black
  have sy := (bottom_shape hn b.mate b.rook b.black).1
  have byq := a.black; have bys := b.black
  have x := congrArg Prod.snd wk
  have y := congrArg Prod.snd bk
  rw [abs_le] at near
  fin_cases i <;> simp [d4Apply] at x y ⊢ <;> omega

private theorem transport {n : ℕ} {i : Fin 8} (flat : i=0 ∨ i=1) (q : Pos) (z : ℤ) :
    mapPos n i (raised q z)=raised (mapPos n i q) z := by
  rcases flat with rfl|rfl <;> rfl

theorem same_raised {n : ℕ} {q s : Pos} (hn : 3≤n) (a : Bottom n q) (b : Bottom n s)
    (eq : orbit n q=orbit n s) (z : ℤ) : orbit n (raised q z)=orbit n (raised s z) := by
  obtain ⟨i,hi⟩ := image_of_orbit eq
  have flat := orientation hn a b (congrArg Pos.wk hi) (congrArg Pos.bk hi)
  rw [←hi,←transport flat,orbit_mapPos]

private theorem black_turn {n : ℕ} {q : Pos} (a : Bottom n q) : q.wtm=false :=
  Bool.eq_false_iff.mpr (((mateIn_zero_iff _ _).mp a.mate.2.1).1)

theorem separate {n : ℕ} {q s : Pos} {z t : ℤ} (hn : 3≤n) (a : Bottom n q) (b : Bottom n s)
    (eq : orbit n (raised q z)=orbit n (raised s t)) : orbit n q=orbit n s ∧ z=t := by
  obtain ⟨i,hi⟩ := image_of_orbit eq
  have wk := congrArg Pos.wk hi
  have bk := congrArg Pos.bk hi
  have flat := orientation hn a b wk bk
  rw [transport flat] at hi
  have rx := congrArg (fun p : Pos => p.wr.1) hi
  have zy := congrArg (fun p : Pos => p.wr.2) hi
  have ry : (mapPos n i q).wr.2=0 := by rcases flat with rfl|rfl <;> exact a.rook
  have es : mapPos n i q=s := pos_ext wk (Prod.ext rx (ry.trans b.rook.symm)) bk
    ((black_turn a).trans (black_turn b).symm)
  exact ⟨by rw [←es,orbit_mapPos],zy⟩

theorem decompose {n : ℕ} {p : Pos} (hn : 3≤n) (p1 : HasDTM n 1 p) :
    ∃ (q : Pos) (z : ℤ), Bottom n q ∧ 0<z ∧ z<n ∧ orbit n p=orbit n (raised q z) := by
  obtain ⟨leg,turn,w,r,mv,mate⟩ := one.mp p1
  let q : Pos := ⟨w,r,p.bk,false⟩
  obtain ⟨i,bottom⟩ := normalize (q:=q) mate
  have eqbk : (mapPos n i q).bk=(mapPos n i p).bk := rfl
  have moved := (move_d4 n i _ _ _ _ _).mp mv
  obtain ⟨lo,hi,eq⟩ := origin hn bottom ((legal_d4 _ _ _).mp leg) turn eqbk moved
  exact ⟨_,_,bottom,lo,hi,by rw [←eq,orbit_mapPos]⟩
end RookOne

/-! The rank parameter gives an exact product on the original D4 orbits. -/
namespace RookOne
open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

abbrev Orbits (n k : ℕ) := {o : Set Pos // ∃ p, HasDTM n k p ∧ o=orbit n p}

private theorem bottom_rep {n : ℕ} (o : Orbits n 0) :
    ∃ q, Bottom n q ∧ o.val=orbit n q := by
  obtain ⟨p,mate,eq⟩ := o.property
  obtain ⟨i,b⟩ := normalize mate
  exact ⟨_,b,by rw [orbit_mapPos,eq]⟩

def level {n : ℕ} (h : Fin (n-1)) : ℤ := (h.val:ℤ)+1

theorem exact_count (n : ℕ) (hn : 3≤n) : A n 1=A n 0 * (n-1) := by
  classical
  choose rep bottom val using (bottom_rep (n:=n))
  let f : Orbits n 0 × Fin (n-1) → Orbits n 1 := fun (o,h) =>
    ⟨orbit n (raised (rep o) (level h)),_,raised_mate hn (bottom o) (by unfold level; omega)
      (by have := h.isLt; unfold level; omega),rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨a,h⟩ ⟨b,k⟩ eq
    have pair := separate hn (bottom a) (bottom b) (congrArg Subtype.val eq)
    have height : level h=level k := pair.2
    have ob : a.val=b.val := (val a).trans (pair.1.trans (val b).symm)
    exact Prod.ext (Subtype.ext ob) (Fin.ext (by change h.val=k.val; change (h.val:ℤ)+1=(k.val:ℤ)+1 at height; omega))
  have sur : Function.Surjective f := by
    rintro ⟨o,p,hp,rfl⟩
    obtain ⟨q,z,b,lo,hi,eq⟩ := decompose hn hp
    let a : Orbits n 0 := ⟨orbit n q,q,b.mate,rfl⟩
    let h : Fin (n-1) := ⟨(z-1).toNat,by omega⟩
    have e : level h=z := by dsimp [level,h]; omega
    refine ⟨⟨a,h⟩,Subtype.ext ?_⟩
    change orbit n (raised (rep a) (level h))=orbit n p
    rw [e]
    exact (same_raised hn (bottom a) b (val a).symm z).trans eq.symm
  have card := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod,Nat.card_fin] at card
  exact card.symm

theorem original : OMA.R_oeis_a358339_R1.H1 := by
  intro n hn _
  rw [exact_count n hn,exact_count (n+1) (by omega)]
  have lt := a_zero_lt n hn
  exact (Nat.mul_lt_mul_of_pos_right lt (by omega : 0<n-1)).trans_le
    (Nat.mul_le_mul_left _ (by omega))

end RookOne

theorem OMA.solution : OMA.R_oeis_a358339_R1.H1 := RookOne.original
