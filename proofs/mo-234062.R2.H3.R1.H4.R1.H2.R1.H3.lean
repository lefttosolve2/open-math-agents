import OMAReductions.R_mo_234062_R2_H3_R1_H4_R1_H2_R1

/-! # mo-234062 path cells: 121 <= m <= 290 (10 m-groups)

Exact Nat fixed-point kernel checks of the path cells of each m-group (`decide +kernel`) plus the WDHPC5
soundness layer adapted from merged proofs/mo-234062.R2.H3.R1.H4.R1.H3.R1.H4.lean. -/

namespace WDHPC5
def D : Nat := 18446744073709551616
abbrev I := Nat × Nat
def iadd (a b : I) : I := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def isub (a b : I) : I := (Nat.sub a.1 b.2, Nat.sub a.2 b.1)
def imul (a b : I) : I := (Nat.div (Nat.mul a.1 b.1) D, Nat.div (Nat.add 18446744073709551615 (Nat.mul a.2 b.2)) D)
def idiv (a b : I) : I := (Nat.div (Nat.mul a.1 D) b.2, Nat.div (Nat.add (Nat.mul a.2 D) (Nat.sub b.1 1)) b.1)
def ONE : I := (D, D)
def iinv (b : I) : I := idiv ONE b
def isqAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x => let y := Nat.div (Nat.add x (Nat.div n x)) 2; if Nat.blt y x then isqAux f n y else x
/-- self-checking floor sqrt: a valid lower bound of √n whatever the Newton fuel did -/
def isqrt (n : Nat) : Nat := if n == 0 then 0 else
  let r := isqAux 20 n (Nat.mul (Nat.pow 2 (Nat.div (Nat.log2 n) 2)) 2)
  if Nat.ble (Nat.mul r r) n && Nat.blt n (Nat.mul (Nat.add r 1) (Nat.add r 1)) then r else Nat.pow 2 (Nat.div (Nat.log2 n) 2)
/-- self-checking upper bound of √n -/
def isqrtUp (n : Nat) : Nat := let r := isqrt n; let r2 := if Nat.blt (Nat.mul r r) n then Nat.add r 1 else r
  if Nat.ble n (Nat.mul r2 r2) then r2 else n
def isq (a : I) : I := (isqrt (Nat.mul a.1 D), isqrtUp (Nat.mul a.2 D))
def cq (p q : Nat) : I := (Nat.div (Nat.mul p D) q, Nat.div (Nat.add (Nat.mul p D) (Nat.sub q 1)) q)
def HALF : I := cq 1 2
def QUARTER : I := cq 1 4
def C008 : I := cq 2 25
def C016 : I := cq 4 25
def C2 : I := cq 2 1
def C4 : I := cq 4 1
def C116 : I := cq 1 16
def I3 : I := cq 1 3
def rOf : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | f + 1, z, r => if Nat.ble z (Nat.shiftLeft (Nat.shiftRight D 2) r) then r else rOf f z (Nat.add r 1)
def sqUp : Nat → Nat → Nat
  | 0, h => h
  | n + 1, h => sqUp n (Nat.div (Nat.add 18446744073709551615 (Nat.mul h h)) D)
def sqDn : Nat → Nat → Nat
  | 0, h => h
  | n + 1, h => sqDn n (Nat.div (Nat.mul h h) D)
def expLoAux : Nat → I → I → I
  | 0, _, p => p
  | j + 1, Y, p => expLoAux j Y (iadd ONE (imul (imul Y (cq 1 (Nat.add j 1))) p))
def expLo (x : Nat) : Nat :=
  let r := rOf 80 x 0; let y := Nat.shiftRight x r; let p := expLoAux 8 (y, y) ONE
  sqDn r p.1
def expHiAux : Nat → Nat → I → I → Nat → Nat → Nat × Nat
  | 0, _, _, _, ev, od => (ev, od)
  | f + 1, j, Y, t, ev, od =>
    let t2 := imul (imul t Y) (cq 1 j)
    if Nat.beq (Nat.mod j 2) 0 then expHiAux f (Nat.add j 1) Y t2 (Nat.add ev t2.1) od else expHiAux f (Nat.add j 1) Y t2 ev (Nat.add od t2.2)
def expHi (x : Nat) : Nat :=
  let r := rOf 80 x 0; let y := Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r
  let e := expHiAux 7 1 (y, y) ONE D 0; let L := max (Nat.sub e.1 e.2) 1
  sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub L 1)) L)
def sinhK (un ud : Nat) : I :=
  let xl := Nat.div (Nat.mul un D) (Nat.mul 2 ud); let xh := Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud)
  let El := expLo xl; let Eh := expHi xh
  (Nat.div (Nat.sub El (Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El)) 2, Nat.div (Nat.add (Nat.sub Eh (Nat.div (Nat.mul D D) Eh)) 1) 2)
def expnegUp (z : Nat) : Nat :=
  if Nat.ble (Nat.mul 45 D) z then 1 else
  let r := rOf 80 z 0; let y := Nat.shiftRight z r; let Y : I := (y, y)
  let p1 := iadd ONE (imul Y QUARTER); let p2 := iadd ONE (imul (imul Y I3) p1)
  let p3 := iadd ONE (imul (imul Y HALF) p2); let p := iadd ONE (imul Y p3)
  sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1)
/-- Abel accumulation (from the last cell): (running suffix max, ΣΔα·U, ΣΔβ⁺·U, ΣΔβ⁻·U); exact grids skip the suffix max -/
def abelRev (ex : Bool) : List (Nat × Nat × Nat × Nat × Nat) → List Nat → Nat × Nat × Nat × Nat
  | [], _ => (0, 0, 0, 0)
  | _ :: _, [] => (0, 0, 0, 0)
  | c :: cs, u :: us =>
    let r := abelRev ex cs us
    let m := if ex then u else max u r.1
    (m, Nat.add r.2.1 (Nat.mul c.2.2.1 m), Nat.add r.2.2.1 (Nat.mul c.2.2.2.1 m), Nat.add r.2.2.2 (Nat.mul c.2.2.2.2 m))
def abel (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (U : List Nat) : Nat × Nat × Nat :=
  let a := abelRev ex cells U; (Nat.div (Nat.add 18446744073709551615 a.2.1) D, a.2.2.1, a.2.2.2)
def cdiv (a b : Nat) : Nat := Nat.div (Nat.add a (Nat.sub b 1)) b
/-- upper bound of 2(P/m + Q/m²), Q = Q⁺ − Q⁻ as one signed number, over m ∈ [mlo, m2] -/
def corrUp (a : Nat × Nat × Nat) (mlo m2 : Nat) : Nat :=
  if Nat.ble a.2.2 a.2.1 then Nat.add (cdiv (Nat.mul 2 a.1) mlo) (cdiv (Nat.mul 2 (Nat.sub a.2.1 a.2.2)) (Nat.mul mlo mlo))
  else Nat.sub (cdiv (Nat.mul 2 a.1) mlo) (Nat.div (Nat.mul 2 (Nat.sub a.2.2 a.2.1)) (Nat.mul m2 m2))
def halfCorrUp (a : Nat × Nat × Nat) (mlo m2 : Nat) : Nat :=
  if Nat.ble a.2.2 a.2.1 then Nat.add (cdiv a.1 mlo) (cdiv (Nat.sub a.2.1 a.2.2) (Nat.mul mlo mlo))
  else Nat.sub (cdiv a.1 mlo) (Nat.div (Nat.sub a.2.2 a.2.1) (Nat.mul m2 m2))
def hoist (S : I) : I × I × I :=
  let s2 := imul S S
  if Nat.blt 0 S.1 then (let A := iinv S; let A2 := imul A A; (A2, isq (iadd ONE A2), s2)) else ((0, 0), (0, 0), s2)
/-- (n, iR, isk2, Yt, e, sk) -/
def prof2 (S K M iM : I) (H : I × I × I) : I × I × I × I × I × I :=
  let k2 := imul K K; let om := isub ONE k2; let isk2 := iinv (iadd ONE (imul H.2.2 k2))
  let t : I × I × I := if Nat.blt 0 H.1.1 then
      (let R := isq (iadd H.1 k2); (idiv om (iadd H.2.1 R), iinv R, (0, 0)))
    else (let sk := isq (iadd ONE (imul H.2.2 k2)); let s1 := isq (iadd ONE H.2.2); (idiv (imul S om) (iadd s1 sk), idiv S sk, sk))
  let Yt := imul t.1 (iadd (imul M HALF) (imul isk2 QUARTER))
  (t.1, t.2.1, isk2, Yt, imul C008 (imul t.2.1 iM), t.2.2)
def n0parts (S M iM : I) : I × I × I :=
  let s1 := isq (iadd ONE (imul S S))
  let n0 : I := if Nat.blt 0 S.1 then (let A := iinv S; let c := isq (iadd ONE (imul A A)); iinv (iadd c A)) else idiv S (iadd s1 ONE)
  let omn0 := idiv (iadd ONE (iinv (iadd s1 S))) (iadd s1 ONE); let h := imul HALF iM
  (imul n0 (iadd ONE h), isub omn0 (imul n0 h), s1)
def cellU (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : Nat) : Nat × Nat × Nat :=
  let K : I := (ka, kb); let p := prof2 S K M iM H; let W1 := iadd (isub ONE K) iM
  let iR := p.2.1; let Yt := p.2.2.2.1; let e := p.2.2.2.2.1
  let jf := imul W1 (iadd (imul C2 (imul Yt e)) (imul e e))
  let eoB : I := if Nat.blt 0 g0.1 then idiv (imul C016 (imul iR iM2)) g0
    else (let skx := isq (iadd ONE (imul H.2.2 (imul K K))); idiv (imul C016 (iadd s1 ONE)) (imul (imul M M) (imul skx (iadd ONE (imul HALF iM)))))
  let ef := imul W1 (imul (imul C008 iR) (iadd ONE eoB))
  let yf := imul W1 (imul (iadd Y0 e) e)
  (jf.2, ef.2, yf.2)
/-- block claim (Jn, Dn, B, J2c) -/
def blockVal (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m2 : Nat) : Nat × Nat × Nat × Nat :=
  let S : I := (S1, S2); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M
  let q := n0parts S M iM; let g0 := q.1; let omg0 := q.2.1; let s1 := q.2.2; let Y0 := imul (imul M HALF) g0
  let H := hoist S; let iM2 := imul iM iM
  let U := cells.map (fun c => cellU S M iM g0 Y0 s1 iM2 H c.1 c.2.1)
  let a1 := abel ex cells (U.map (fun u => u.1))
  let a2 := abel ex cells (U.map (fun u => u.2.1))
  let a3 := abel ex cells (U.map (fun u => u.2.2))
  let main := imul (imul (iadd ONE iM) (imul omg0 (iadd ONE g0))) QUARTER
  (Nat.sub main.1 (corrUp a1 mc m2), Nat.sub (imul (imul (iadd ONE iM) omg0) HALF).1 (corrUp a2 mc m2), Y0.1,
   Nat.add (imul (imul (iadd ONE iM) (imul g0 g0)) C116).2 (halfCorrUp a3 mc m2))
/-- grid-point lists (Vv, nl, eh) at the point enclosure (S1, S2), m in [mc, m2] (eh: m in [m1, m2]) -/
def ptLists (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m1 m2 : Nat) : List (Nat × Nat × Nat) :=
  let Sp : I := (S1, S2); let s1p := isq (iadd ONE (imul Sp Sp)); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M
  let iMall := iinv (Nat.mul m1 D, Nat.mul m2 D)
  cells.map (fun c =>
    let K : I := (c.1, c.2.1); let sk := isq (iadd ONE (imul (imul Sp Sp) (imul K K))); let om := isub ONE (imul K K)
    let Vn := iadd (idiv om (imul C4 (imul (iadd s1p sk) sk))) (imul C008 iM); let W1 := iadd (isub ONE K) iM
    ((imul W1 (imul Vn Vn)).2, (idiv (imul Sp om) (iadd s1p sk)).1, (imul C008 (imul (idiv Sp sk) iMall)).2))
def saOf (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (Vv : List Nat) (mc : Nat) : Nat :=
  let a := abel ex cells Vv; Nat.add a.1 (cdiv (Nat.sub a.2.1 a.2.2) mc)
def ddOK (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m2 tp tq : Nat) : Bool :=
  let S : I := (S1, S2); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M; let T := cq tp tq; let H := hoist S
  let U := cells.map (fun c =>
    let K : I := (c.1, c.2.1); let p := prof2 S K M iM H
    let n := p.1; let isk2 := p.2.2.1; let Yt := p.2.2.2.1; let e := p.2.2.2.2.1
    let X := iadd Yt e; let Gp := isub (isub (imul (imul M HALF) (isub ONE n)) (imul n (imul isk2 QUARTER))) e
    let e1 := expnegUp (imul T Gp).1; let e2 := expnegUp (imul (imul C2 T) X).1
    let W2 := isub ONE (imul K (idiv M (iadd M ONE)))
    (imul (imul C2 W2) (imul (e1, e1) (iadd ONE (e2, e2)))).2)
  let a := abel ex cells U
  let tl := expnegUp (imul T (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1
  Nat.blt (Nat.add (Nat.add (Nat.mul a.1 m2) a.2.1) (cdiv (Nat.mul 4 tl) (Nat.add mc 1))) (Nat.add D a.2.2)
def pbOK (p q m2 Sb : Nat) (blks : List (Nat × Nat × Nat)) : Bool :=
  let pm := Nat.mul p m2
  let F : Nat × Nat := if Nat.blt (Nat.mul 2 q) pm then (Nat.mul (Nat.mul 2 q) (Nat.sub pm (Nat.mul 2 q)), Nat.mul pm pm) else (Nat.sub (Nat.mul 6 q) pm, Nat.mul 12 q)
  blks.all (fun b =>
    let eb := expnegUp (Nat.div (Nat.mul p b.2.1) q)
    (Nat.blt 0 b.1 && Nat.blt eb D &&
      Nat.blt (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow p 3)) (Nat.mul m2 m2)) (Nat.mul Sb D)) (Nat.mul (Nat.mul 24 (Nat.pow q 3)) (Nat.mul (Nat.sub D eb) b.1)))
    || Nat.blt (Nat.mul (Nat.mul (Nat.mul 8 m2) F.2) (Nat.add (Nat.mul (Nat.mul p p) (Nat.mul m2 Sb)) (Nat.mul (Nat.mul 24 (Nat.mul q q)) b.2.2)))
         (Nat.mul (Nat.mul (Nat.mul 24 (Nat.mul q q)) D) (Nat.mul (Nat.add m2 1) F.1)))
def chainOK : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], pp, pq, tp, tq => Nat.beq (Nat.mul pp tq) (Nat.mul tp pq)
  | c :: r, pp, pq, tp, tq => Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainOK r c.2.2.1 c.2.2.2 tp tq
def i0OK (un0 ud0 una uda p q i0 : Nat) : Bool :=
  Nat.beq i0 0 || Nat.ble (Nat.add (Nat.mul (Nat.mul un0 uda) q) (Nat.mul (Nat.mul p ud0) uda)) (Nat.mul (Nat.mul una ud0) q)
def ptOK (m1 : Nat) (x : Nat × Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt 0 x.2.1 && Nat.ble m1 x.2.2.2.2 && (sinhK x.1 x.2.1 == (x.2.2.1, x.2.2.2.1)) &&
  (Nat.beq x.2.2.2.2 m1 || Nat.blt (Nat.mul (Nat.mul 2025 (Nat.pow (Nat.sub x.2.2.2.2 1) 3)) (Nat.pow D 4)) (Nat.mul 208 (Nat.pow x.2.2.1 4)))
/-- exp-refined Sb from the point lists of i0 (Vv, nl) and ib (eh) -/
def sbExp (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (L0 Lb : List (Nat × Nat × Nat)) (tap taq mcr : Nat) : Nat :=
  let TA := cq tap taq; let mh : I := (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2)
  let Ub := (L0.zip Lb).map (fun x =>
    let lo := isub (imul mh (x.1.2.1, x.1.2.1)) (x.2.2.2, x.2.2.2); let exv := expnegUp (imul TA lo).1
    (imul (x.1.1, x.1.1) (exv, exv)).2)
  let a := abel ex cells Ub; Nat.add a.1 (cdiv (Nat.sub a.2.1 a.2.2) mcr)

structure GD where
  m1 : Nat
  m2 : Nat
  gc : List (Nat × Nat × Nat × Nat × Nat)
  gm : List (Nat × Nat × Nat × Nat × Nat)
  gf : List (Nat × Nat × Nat × Nat × Nat)
  gd : List (Nat × Nat × Nat × Nat × Nat)
  xf : Bool
  UG : List (Nat × Nat × Nat × Nat × Nat)
  BC : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  SA : List (Nat × Nat)
  np : Nat
  RW : List (Bool × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat))
def z5 : Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0)
def z7 : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0, 0, 0)
def zr : Bool × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) := (false, 0, 1, [])
def GD.grid (G : GD) (c : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  if Nat.beq c 0 then G.gc else if Nat.beq c 1 then G.gm else if Nat.beq c 2 then G.gf else G.gd
def GD.ex (G : GD) (c : Nat) : Bool := Nat.beq c 2 && G.xf
def lookSA : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: r, i => if Nat.beq x.1 i then x.2 else lookSA r i
def hasSA : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | x :: r, i => Nat.beq x.1 i || hasSA r i
/-- block k: (i, i2, grid code (4 = irrelevant: no claims), Jn, Dn, B, J2c) recomputed -/
def blkOK (G : GD) (k : Nat) : Bool :=
  let b := G.BC.getD k z7; let u := G.UG.getD b.1 z5; let u2 := G.UG.getD b.2.1 z5
  Nat.beq b.2.2.1 4 || blockVal (G.ex b.2.2.1) (G.grid b.2.2.1) u.2.2.1 u2.2.2.2.1 u.2.2.2.2 G.m2 == b.2.2.2
def ptsOK (G : GD) (j : Nat) : Bool :=
  ((G.SA.drop (Nat.mul 8 j)).take 8).all (fun x =>
    let u := G.UG.getD x.1 z5
    saOf false G.gm ((ptLists G.gm u.2.2.1 u.2.2.2.1 u.2.2.2.2 G.m1 G.m2).map (fun y => y.1)) u.2.2.2.2 == x.2)
def ugOK (x y : Nat × Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt (Nat.mul x.1 y.2.1) (Nat.mul y.1 x.2.1) && Nat.ble x.2.2.2.2 y.2.2.2.2
def bcOK (G : GD) : Bool :=
  Nat.blt 0 G.BC.length && Nat.beq (G.BC.headD z7).1 0 && Nat.beq (G.BC.getLastD z7).2.1 (Nat.sub G.UG.length 1) &&
  (G.BC.zip G.BC.tail).all (fun p => Nat.beq p.1.2.1 p.2.1) && G.BC.all (fun b => Nat.blt b.1 b.2.1)
def planOK (G : GD) : Bool :=
  Nat.ble 1 G.m1 && Nat.ble G.m1 G.m2 && Nat.beq (G.UG.headD z5).1 0 &&
  G.UG.all (ptOK G.m1) && (G.UG.zip G.UG.tail).all (fun p => ugOK p.1 p.2) && bcOK G &&
  Nat.ble G.SA.length (Nat.mul 8 G.np) && Nat.beq G.RW.length G.BC.length &&
  Nat.blt (Nat.mul (Nat.mul 2025 (Nat.pow G.m2 3)) (Nat.pow D 4)) (Nat.mul 208 (Nat.pow (G.UG.getLastD z5).2.2.1 4)) &&
  Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D
def minJn : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], m => m
  | b :: r, m => minJn r (min m b.2.2.2.1)
/-- Jensen cells consecutive from 0 to τ_D, all denominators positive (replaces the kit's chainOK) -/
def chainP : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], pp, pq, tp, tq => Nat.beq (Nat.mul pp tq) (Nat.mul tp pq)
  | c :: r, pp, pq, tp, tq => Nat.blt 0 c.2.1 && Nat.blt 0 c.2.2.2 && Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainP r c.2.2.1 c.2.2.2 tp tq
/-- one Jensen cell (tap, taq, tbp, tbq, i0, exp grid code: 0 none, 1 mid, 2 fine) of row r = [ia, ib] -/
def cellOK (G : GD) (r ia ib Jl : Nat) (c : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let p := c.2.2.1; let q := c.2.2.2.1; let i0 := c.2.2.2.2.1; let e := c.2.2.2.2.2
  let u0 := G.UG.getD i0 z5; let ua := G.UG.getD ia z5; let ub := G.UG.getD ib z5; let sa := lookSA G.SA i0
  let blks := ((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))
  hasSA G.SA i0 && i0OK u0.1 u0.2.1 ua.1 ua.2.1 p q i0 &&
  Nat.blt (Nat.mul (Nat.mul (Nat.mul p p) G.m2) sa) (Nat.mul (Nat.mul 6 (Nat.mul q q)) Jl) &&
  (if Nat.beq e 0 then pbOK p q G.m2 sa blks else
    pbOK p q G.m2 (sbExp (G.ex e) (G.grid e) (ptLists (G.grid e) u0.2.2.1 u0.2.2.2.1 u0.2.2.2.2 G.m1 G.m2)
      (ptLists (G.grid e) ub.2.2.1 ub.2.2.2.1 ub.2.2.2.2 G.m1 G.m2) c.1 c.2.1 ua.2.2.2.2) blks)
def rowOK (G : GD) (r ia ib : Nat) (dd : Bool) (tp tq : Nat) (cells : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let ua := G.UG.getD ia z5; let ub := G.UG.getD ib z5
  let Jl := minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)
  Nat.blt 0 tq &&
  (!dd || ddOK false G.gd ua.2.2.1 ub.2.2.2.1 ua.2.2.2.2 G.m2 tp tq) &&
  chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq &&
  (dd || Nat.ble (Nat.mul ub.1 tq) (Nat.mul tp ub.2.1) || Nat.ble (Nat.mul 21973 tq) (Nat.mul tp 10000)) &&
  cells.all (cellOK G r ia ib Jl)
/-- row of block r, all data read from G; an irrelevant block (code 4) only has to satisfy mc > m2 at its first point -/
def rowOK' (G : GD) (r : Nat) : Bool :=
  let b := G.BC.getD r z7; let w := G.RW.getD r zr
  if Nat.beq b.2.2.1 4 then Nat.blt G.m2 (G.UG.getD b.1 z5).2.2.2.2 else rowOK G r b.1 b.2.1 w.1 w.2.1 w.2.2.1 w.2.2.2
def allR (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allR f n && f n
theorem allR_succ (f : Nat → Bool) (n : Nat) (h1 : allR f n = true) (h2 : f n = true) : allR f (n + 1) = true := by
  show (allR f n && f n) = true
  rw [h1, h2]; rfl
theorem allR_zero (f : Nat → Bool) : allR f 0 = true := rfl
/-- everything the soundness assembly (S5) needs from one group -/
def groupOK (G : GD) : Prop :=
  planOK G = true ∧ allR (blkOK G) G.BC.length = true ∧ allR (ptsOK G) G.np = true ∧ allR (rowOK' G) G.BC.length = true

def Mem (x : ℝ) (a : I) : Prop := (a.1 : ℝ) ≤ x * D ∧ x * D ≤ a.2
def Lo (x : ℝ) (a : I) : Prop := (a.1 : ℝ) ≤ x * D
set_option maxHeartbeats 2000000 in
lemma D_pos : (0 : ℝ) < (D : ℝ) := by unfold D; norm_num
set_option maxHeartbeats 2000000 in
lemma D_posN : 0 < D := by unfold D; norm_num
set_option maxHeartbeats 2000000 in
lemma D_eq : (D : ℝ) = 2 ^ 64 := by unfold D; norm_num
set_option maxHeartbeats 2000000 in
lemma D_eqN : D = 2 ^ 64 := by unfold D; norm_num
set_option maxHeartbeats 2000000 in
lemma le_ceil_div (m n : ℕ) (hn : 0 < n) : (m : ℝ) / n ≤ (((m + (n - 1)) / n : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod (m + (n - 1)) n
  have h2 := Nat.mod_lt (m + (n - 1)) hn
  have key : m ≤ (m + (n - 1)) / n * n := by
    rw [Nat.mul_comm]
    generalize n * ((m + (n - 1)) / n) = t at h1 ⊢
    generalize (m + (n - 1)) % n = r at h1 h2
    omega
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast key
set_option maxHeartbeats 2000000 in
lemma le_ceil_divD (m : ℕ) : (m : ℝ) / D ≤ (((18446744073709551615 + m) / D : ℕ) : ℝ) := by
  have h : (18446744073709551615 : ℕ) = D - 1 := by unfold D; norm_num
  rw [h, Nat.add_comm]; exact le_ceil_div m D D_posN
set_option maxHeartbeats 2000000 in
lemma mem_add {x y : ℝ} {a b : I} (hx : Mem x a) (hy : Mem y b) : Mem (x + y) (iadd a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  refine ⟨?_, ?_⟩ <;> simp only [iadd, Nat.add_eq, Nat.cast_add] <;> linarith
set_option maxHeartbeats 2000000 in
lemma lo_add {x y : ℝ} {a b : I} (hx : Lo x a) (hy : Lo y b) : Lo (x + y) (iadd a b) := by
  unfold Lo at *; simp only [iadd, Nat.add_eq, Nat.cast_add]; linarith
set_option maxHeartbeats 2000000 in
lemma mem_sub {x y : ℝ} {a b : I} (hx : Mem x a) (hy : Mem y b) : Mem (max (x - y) 0) (isub a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  refine ⟨?_, ?_⟩ <;> simp only [isub, Nat.sub_eq]
  · rcases le_total a.1 b.2 with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; exact mul_nonneg (le_max_right _ _) hD.le
    · rw [Nat.cast_sub h]
      have : x * D - y * D ≤ max (x - y) 0 * D := by
        rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
      linarith
  · rcases le_total (x - y) 0 with h | h
    · rw [max_eq_right h, zero_mul]; exact Nat.cast_nonneg _
    · rw [max_eq_left h]
      have hxy : y * D ≤ x * D := mul_le_mul_of_nonneg_right (by linarith) hD.le
      have hba : b.1 ≤ a.2 := by
        have : (b.1 : ℝ) ≤ a.2 := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hba, sub_mul]; linarith
set_option maxHeartbeats 2000000 in
lemma mem_sub' {x y : ℝ} {a b : I} (hxy : y ≤ x) (hx : Mem x a) (hy : Mem y b) : Mem (x - y) (isub a b) := by
  have h := mem_sub hx hy
  rwa [max_eq_left (by linarith)] at h
set_option maxHeartbeats 2000000 in
lemma mem_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Mem x a) (hy : Mem y b) : Mem (x * y) (imul a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have hyD : 0 ≤ y * D := mul_nonneg hy0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD0]; ring
  refine ⟨?_, ?_⟩ <;> simp only [imul, Nat.mul_eq, Nat.add_eq]
  · calc ((a.1 * b.1 / D : ℕ) : ℝ) ≤ ((a.1 * b.1 : ℕ) : ℝ) / D := Nat.cast_div_le
      _ = (a.1 : ℝ) * b.1 / D := by push_cast; ring
      _ ≤ x * D * (y * D) / D := by
          rw [div_le_div_iff_of_pos_right hD]
          exact mul_le_mul h1 h3 (Nat.cast_nonneg _) hxD
      _ = x * y * D := e
  · calc x * y * D = x * D * (y * D) / D := e.symm
      _ ≤ (a.2 : ℝ) * b.2 / D := by
          rw [div_le_div_iff_of_pos_right hD]
          exact mul_le_mul h2 h4 hyD (le_trans hxD h2)
      _ = ((a.2 * b.2 : ℕ) : ℝ) / D := by push_cast; ring
      _ ≤ _ := le_ceil_divD _
set_option maxHeartbeats 2000000 in
lemma lo_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Lo x a) (hy : Lo y b) : Lo (x * y) (imul a b) := by
  unfold Lo at *
  have hD := D_pos
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD.ne']; ring
  simp only [imul, Nat.mul_eq, Nat.add_eq]
  calc ((a.1 * b.1 / D : ℕ) : ℝ) ≤ ((a.1 * b.1 : ℕ) : ℝ) / D := Nat.cast_div_le
    _ = (a.1 : ℝ) * b.1 / D := by push_cast; ring
    _ ≤ x * D * (y * D) / D := by
        rw [div_le_div_iff_of_pos_right hD]
        exact mul_le_mul hx hy (Nat.cast_nonneg _) hxD
    _ = x * y * D := e
set_option maxHeartbeats 2000000 in
lemma mem_div {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hb : 0 < b.1) (hx : Mem x a) (hy : Mem y b) :
    Mem (x / y) (idiv a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  have hb1 : (0 : ℝ) < b.1 := by exact_mod_cast hb
  have hb2 : (0 : ℝ) < b.2 := lt_of_lt_of_le hb1 (le_trans h3 h4)
  have hq : 0 ≤ x / y * D := mul_nonneg (div_nonneg hx0 hy0.le) hD.le
  have e : x / y * D * (y * D) = x * D * D := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hy0.ne']; ring
  refine ⟨?_, ?_⟩ <;> simp only [idiv, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  · calc ((a.1 * D / b.2 : ℕ) : ℝ) ≤ ((a.1 * D : ℕ) : ℝ) / b.2 := Nat.cast_div_le
      _ ≤ x / y * D := by
          rw [div_le_iff₀ hb2]
          calc ((a.1 * D : ℕ) : ℝ) = (a.1 : ℝ) * D := by push_cast; ring
            _ ≤ x * D * D := mul_le_mul_of_nonneg_right h1 hD.le
            _ = x / y * D * (y * D) := e.symm
            _ ≤ x / y * D * b.2 := mul_le_mul_of_nonneg_left h4 hq
  · calc x / y * D ≤ ((a.2 * D : ℕ) : ℝ) / b.1 := by
          rw [le_div_iff₀ hb1]
          calc x / y * D * b.1 ≤ x / y * D * (y * D) := mul_le_mul_of_nonneg_left h3 hq
            _ = x * D * D := e
            _ ≤ (a.2 : ℝ) * D := mul_le_mul_of_nonneg_right h2 hD.le
            _ = ((a.2 * D : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := le_ceil_div _ _ hb
set_option maxHeartbeats 2000000 in
lemma mem_cq (p q : ℕ) (hq : 0 < q) : Mem ((p : ℝ) / q) (cq p q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨?_, ?_⟩ <;> simp only [cq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  · calc ((p * D / q : ℕ) : ℝ) ≤ ((p * D : ℕ) : ℝ) / q := Nat.cast_div_le
      _ = (p : ℝ) / q * D := by push_cast; ring
  · calc (p : ℝ) / q * D = ((p * D : ℕ) : ℝ) / q := by push_cast; ring
      _ ≤ _ := le_ceil_div _ _ hq
set_option maxHeartbeats 2000000 in
lemma mem_ONE : Mem 1 ONE := by unfold Mem ONE; simp
set_option maxHeartbeats 2000000 in
lemma mem_pt (y : ℕ) : Mem ((y : ℝ) / D) (y, y) := by
  have hD := D_pos
  show (y : ℝ) ≤ (y : ℝ) / D * D ∧ (y : ℝ) / D * D ≤ y
  rw [div_mul_cancel₀ _ hD.ne']; exact ⟨le_rfl, le_rfl⟩
set_option maxHeartbeats 2000000 in
lemma pow_half_log2_sq_le (n : ℕ) (hn : n ≠ 0) : 2 ^ (Nat.log2 n / 2) * 2 ^ (Nat.log2 n / 2) ≤ n := by
  rw [← pow_add, ← two_mul]
  calc 2 ^ (2 * (Nat.log2 n / 2)) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
    _ ≤ n := Nat.log2_self_le hn
set_option maxHeartbeats 2000000 in
lemma isqrt_spec (n : ℕ) : isqrt n * isqrt n ≤ n ∧ (n ≠ 0 → 2 ^ (Nat.log2 n / 2) ≤ isqrt n) := by
  unfold isqrt
  split
  · rename_i h
    have h0 : n = 0 := by simpa using h
    subst h0; simp
  · rename_i h
    have hn : n ≠ 0 := by simpa using h
    have hp := pow_half_log2_sq_le n hn
    dsimp only
    generalize isqAux 20 n (Nat.mul (Nat.pow 2 (Nat.div (Nat.log2 n) 2)) 2) = r
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have h1' : r * r ≤ n := h1
      have h2' : n < (r + 1) * (r + 1) := h2
      refine ⟨h1', fun _ => ?_⟩
      by_contra hlt
      push_neg at hlt
      have h3 : (r + 1) * (r + 1) ≤ 2 ^ (Nat.log2 n / 2) * 2 ^ (Nat.log2 n / 2) := Nat.mul_le_mul hlt hlt
      exact absurd (lt_of_lt_of_le h2' (le_trans h3 hp)) (lt_irrefl n)
    · exact ⟨hp, fun _ => le_refl _⟩
set_option maxHeartbeats 2000000 in
lemma isqrt_sq_le (n : ℕ) : isqrt n * isqrt n ≤ n := (isqrt_spec n).1
set_option maxHeartbeats 2000000 in
lemma one_le_isqrt (n : ℕ) (hn : 1 ≤ n) : 1 ≤ isqrt n :=
  le_trans (Nat.one_le_two_pow) ((isqrt_spec n).2 (by omega))
set_option maxHeartbeats 2000000 in
lemma D_le_isqrt (n : ℕ) (h : D * D ≤ n) : D ≤ isqrt n := by
  have hn : n ≠ 0 := by
    intro h0; rw [h0] at h; have := Nat.mul_pos D_posN D_posN; omega
  have h' : 2 ^ 128 ≤ n := by
    have e : D * D = 2 ^ 128 := by rw [D_eqN]; norm_num
    rw [← e]; exact h
  have h128 : 128 ≤ Nat.log2 n := by
    first
      | exact (Nat.le_log2 hn).2 h'
      | (by_contra hc; push_neg at hc
         have h1 := Nat.lt_log2_self (n := n)
         have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
         omega)
  have h2 := (isqrt_spec n).2 hn
  rw [D_eqN]
  calc 2 ^ 64 ≤ 2 ^ (Nat.log2 n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ isqrt n := h2
set_option maxHeartbeats 2000000 in
lemma sqrt_le_of (n r : ℕ) (h : n ≤ r * r) : Real.sqrt n ≤ r := by
  calc Real.sqrt n ≤ Real.sqrt ((r : ℝ) * r) := Real.sqrt_le_sqrt (by exact_mod_cast h)
    _ = r := Real.sqrt_mul_self (Nat.cast_nonneg r)
set_option maxHeartbeats 2000000 in
lemma le_sqrt_of (n r : ℕ) (h : r * r ≤ n) : (r : ℝ) ≤ Real.sqrt n := by
  calc (r : ℝ) = Real.sqrt ((r : ℝ) * r) := (Real.sqrt_mul_self (Nat.cast_nonneg r)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h)
set_option maxHeartbeats 2000000 in
lemma isqrt_le (n : ℕ) : (isqrt n : ℝ) ≤ Real.sqrt n := le_sqrt_of n _ (isqrt_sq_le n)
set_option maxHeartbeats 2000000 in
lemma sqrt_le_sel (n r2 : ℕ) : Real.sqrt n ≤ (((if Nat.ble n (Nat.mul r2 r2) = true then r2 else n : ℕ)) : ℝ) := by
  split
  · rename_i h; exact sqrt_le_of n r2 (by simpa [Nat.mul_eq] using Nat.le_of_ble_eq_true h)
  · exact sqrt_le_of n n (Nat.le_mul_self n)
set_option maxHeartbeats 2000000 in
lemma sqrt_le_isqrtUp (n : ℕ) : Real.sqrt n ≤ (isqrtUp n : ℝ) := by
  unfold isqrtUp
  exact sqrt_le_sel n _
set_option maxHeartbeats 2000000 in
lemma mem_sqrt {x : ℝ} {a : I} (hx0 : 0 ≤ x) (hx : Mem x a) : Mem (Real.sqrt x) (isq a) := by
  obtain ⟨h1, h2⟩ := hx
  have hD := D_pos
  have hsq : Real.sqrt (x * D * D) = Real.sqrt x * D := by
    rw [mul_assoc, Real.sqrt_mul hx0, Real.sqrt_mul_self hD.le]
  refine ⟨?_, ?_⟩ <;> simp only [isq, Nat.mul_eq]
  · calc ((isqrt (a.1 * D)) : ℝ) ≤ Real.sqrt ((a.1 * D : ℕ) : ℝ) := isqrt_le _
      _ ≤ Real.sqrt (x * D * D) := by
          apply Real.sqrt_le_sqrt; push_cast; exact mul_le_mul_of_nonneg_right h1 hD.le
      _ = Real.sqrt x * D := hsq
  · calc Real.sqrt x * D = Real.sqrt (x * D * D) := hsq.symm
      _ ≤ Real.sqrt ((a.2 * D : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt; push_cast; exact mul_le_mul_of_nonneg_right h2 hD.le
      _ ≤ _ := sqrt_le_isqrtUp _
set_option maxHeartbeats 2000000 in
lemma D_le_isq_one_add (x : I) : D ≤ (isq (iadd ONE x)).1 := by
  show D ≤ isqrt (Nat.mul (Nat.add D x.1) D)
  apply D_le_isqrt
  rw [Nat.mul_eq, Nat.add_eq]
  exact Nat.mul_le_mul_right D (Nat.le_add_right D x.1)
set_option maxHeartbeats 2000000 in
lemma sqDn_le (n : ℕ) : ∀ (h : ℕ) (t : ℝ), (h : ℝ) ≤ D * Real.exp t → (sqDn n h : ℝ) ≤ D * Real.exp (2 ^ n * t) := by
  have hD := D_pos
  induction n with
  | zero =>
    intro h t hh
    have e : sqDn 0 h = h := rfl
    rw [e, pow_zero, one_mul]; exact hh
  | succ n ih =>
    intro h t hh
    have e : sqDn (n + 1) h = sqDn n (Nat.div (Nat.mul h h) D) := rfl
    rw [e]
    have h1 : ((Nat.div (Nat.mul h h) D : ℕ) : ℝ) ≤ D * Real.exp (2 * t) := by
      calc ((Nat.div (Nat.mul h h) D : ℕ) : ℝ) ≤ ((h * h : ℕ) : ℝ) / D := Nat.cast_div_le
        _ = (h : ℝ) * h / D := by push_cast; ring
        _ ≤ (D * Real.exp t) * (D * Real.exp t) / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul hh hh (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hh)
        _ = D * Real.exp (2 * t) := by
            rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; field_simp
    calc (sqDn n (Nat.div (Nat.mul h h) D) : ℝ) ≤ D * Real.exp (2 ^ n * (2 * t)) := ih _ _ h1
      _ = D * Real.exp (2 ^ (n + 1) * t) := by rw [pow_succ]; ring_nf
set_option maxHeartbeats 2000000 in
lemma sqUp_ge (n : ℕ) : ∀ (h : ℕ) (t : ℝ), D * Real.exp t ≤ (h : ℝ) → D * Real.exp (2 ^ n * t) ≤ (sqUp n h : ℝ) := by
  have hD := D_pos
  induction n with
  | zero =>
    intro h t hh
    have e : sqUp 0 h = h := rfl
    rw [e, pow_zero, one_mul]; exact hh
  | succ n ih =>
    intro h t hh
    have e : sqUp (n + 1) h = sqUp n (Nat.div (Nat.add 18446744073709551615 (Nat.mul h h)) D) := rfl
    rw [e]
    simp only [Nat.add_eq, Nat.mul_eq]
    have h0 : 0 ≤ D * Real.exp t := by positivity
    have h1 : D * Real.exp (2 * t) ≤ (((18446744073709551615 + h * h) / D : ℕ) : ℝ) := by
      calc D * Real.exp (2 * t) = (D * Real.exp t) * (D * Real.exp t) / D := by
            rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; field_simp
        _ ≤ (h : ℝ) * h / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul hh hh h0 (le_trans h0 hh)
        _ = ((h * h : ℕ) : ℝ) / D := by push_cast; ring
        _ ≤ _ := le_ceil_divD _
    calc D * Real.exp (2 ^ (n + 1) * t) = D * Real.exp (2 ^ n * (2 * t)) := by rw [pow_succ]; ring_nf
      _ ≤ _ := ih _ _ h1
noncomputable def horL (w : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | j + 1, h => horL w j (1 + w * (1 / ((j : ℝ) + 1)) * h)
set_option maxHeartbeats 2000000 in
lemma lo_cq1 (j : ℕ) : Lo (1 / ((j : ℝ) + 1)) (cq 1 (Nat.add j 1)) := by
  have h := (mem_cq 1 (Nat.add j 1) (Nat.succ_pos j)).1
  unfold Lo; simpa [Nat.add_eq] using h
set_option maxHeartbeats 2000000 in
lemma expLoAux_lo (y : ℕ) (w : ℝ) (hw0 : 0 ≤ w) (hy : (y : ℝ) ≤ w * D) :
    ∀ (j : ℕ) (p : I) (h : ℝ), 0 ≤ h → Lo h p → Lo (horL w j h) (expLoAux j (y, y) p) := by
  intro j
  induction j with
  | zero => intro p h _ hp; exact hp
  | succ j ih =>
    intro p h h0 hp
    have e : expLoAux (j + 1) (y, y) p = expLoAux j (y, y) (iadd ONE (imul (imul (y, y) (cq 1 (Nat.add j 1))) p)) := rfl
    rw [e, show horL w (j + 1) h = horL w j (1 + w * (1 / ((j : ℝ) + 1)) * h) from rfl]
    have hj : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    have hm : 0 ≤ w * (1 / ((j : ℝ) + 1)) * h := mul_nonneg (mul_nonneg hw0 hj) h0
    apply ih _ _ (by linarith)
    apply lo_add (mem_ONE.1)
    apply lo_mul (mul_nonneg hw0 hj) h0 _ hp
    exact lo_mul hw0 hj hy (lo_cq1 j)
set_option maxHeartbeats 2000000 in
lemma horL8 (w : ℝ) : horL w 8 1 = ∑ i ∈ Finset.range 9, w ^ i / (i.factorial : ℝ) := by
  first
    | (simp only [horL, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat]; push_cast; ring)
    | (norm_num [horL, Finset.sum_range_succ, Nat.factorial]; ring)
    | (simp [horL, Finset.sum_range_succ, Nat.factorial]; ring)
set_option maxHeartbeats 2000000 in
lemma sum_le_exp' (w : ℝ) (hw : 0 ≤ w) (n : ℕ) : ∑ i ∈ Finset.range n, w ^ i / (i.factorial : ℝ) ≤ Real.exp w := by
  first
    | exact Real.sum_le_exp_of_nonneg hw n
    | exact Real.sum_div_factorial_le_exp hw n
set_option maxHeartbeats 2000000 in
lemma shiftR_mul_le (x r : ℕ) : Nat.shiftRight x r * 2 ^ r ≤ x := by
  have h : Nat.shiftRight x r = x / 2 ^ r := Nat.shiftRight_eq_div_pow x r
  rw [h]; exact Nat.div_mul_le_self x (2 ^ r)
set_option maxHeartbeats 2000000 in
lemma expLo_le (x : ℕ) : (expLo x : ℝ) ≤ D * Real.exp ((x : ℝ) / D) := by
  have hD := D_pos
  unfold expLo
  dsimp only
  generalize hr : rOf 80 x 0 = r
  generalize hy : Nat.shiftRight x r = y
  have hw0 : (0 : ℝ) ≤ (y : ℝ) / D := by positivity
  have hyw : (y : ℝ) ≤ (y : ℝ) / D * D := le_of_eq (by rw [div_mul_cancel₀ _ hD.ne'])
  have hp := expLoAux_lo y ((y : ℝ) / D) hw0 hyw 8 ONE 1 zero_le_one mem_ONE.1
  rw [horL8] at hp
  have hp2 : ((expLoAux 8 (y, y) ONE).1 : ℝ) ≤ D * Real.exp ((y : ℝ) / D) := by
    have := sum_le_exp' ((y : ℝ) / D) hw0 9
    calc _ ≤ (∑ i ∈ Finset.range 9, ((y : ℝ) / D) ^ i / (i.factorial : ℝ)) * D := hp
      _ ≤ Real.exp ((y : ℝ) / D) * D := mul_le_mul_of_nonneg_right this hD.le
      _ = D * Real.exp ((y : ℝ) / D) := mul_comm _ _
  have hy2 : (y : ℝ) * 2 ^ r ≤ x := by
    have := shiftR_mul_le x r
    rw [hy] at this
    exact_mod_cast this
  calc (sqDn r (expLoAux 8 (y, y) ONE).1 : ℝ) ≤ D * Real.exp (2 ^ r * ((y : ℝ) / D)) := sqDn_le r _ _ hp2
    _ ≤ D * Real.exp ((x : ℝ) / D) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.exp_le_exp.mpr
      calc (2 : ℝ) ^ r * ((y : ℝ) / D) = ((y : ℝ) * 2 ^ r) / D := by ring
        _ ≤ (x : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hy2
set_option maxHeartbeats 2000000 in
lemma exp45 : (2 : ℝ) ^ 64 ≤ Real.exp 45 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 45 = Real.exp 1 ^ 45 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (2 : ℝ) ^ 64 ≤ (2.7 : ℝ) ^ 45 := by norm_num
    _ ≤ Real.exp 1 ^ 45 := by
      first
        | exact pow_le_pow_left₀ (by norm_num) h1.le 45
        | exact pow_le_pow_left (by norm_num) h1.le 45
        | (have h1' := h1.le; gcongr)
set_option maxHeartbeats 2000000 in
lemma P4_le_exp (w : ℝ) (hw : 0 ≤ w) : 1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4)))) ≤ Real.exp w := by
  have h := sum_le_exp' w hw 5
  have e : ∑ i ∈ Finset.range 5, w ^ i / (i.factorial : ℝ) = 1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4)))) := by
    first
      | (simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat]; push_cast; ring)
      | (norm_num [Finset.sum_range_succ, Nat.factorial]; ring)
  linarith
set_option maxHeartbeats 2000000 in
lemma p4_bounds (y : ℕ) :
    D ≤ (iadd ONE (imul (y, y) (iadd ONE (imul (imul (y, y) HALF) (iadd ONE (imul (imul (y, y) I3) (iadd ONE (imul (y, y) QUARTER)))))))).1 ∧
    (((iadd ONE (imul (y, y) (iadd ONE (imul (imul (y, y) HALF) (iadd ONE (imul (imul (y, y) I3) (iadd ONE (imul (y, y) QUARTER)))))))).1 : ℕ) : ℝ)
      ≤ D * Real.exp ((y : ℝ) / D) := by
  have hD := D_pos
  refine ⟨Nat.le_add_right D _, ?_⟩
  set w : ℝ := (y : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hY : Lo w (y, y) := by
    show (y : ℝ) ≤ w * D
    exact le_of_eq (by rw [hw, div_mul_cancel₀ _ hD.ne'])
  have hq4 : Lo (1 / 4) QUARTER := by
    have := (mem_cq 1 4 (by norm_num)).1; unfold Lo QUARTER; simpa using this
  have hq3 : Lo (1 / 3) I3 := by
    have := (mem_cq 1 3 (by norm_num)).1; unfold Lo I3; simpa using this
  have hq2 : Lo (1 / 2) HALF := by
    have := (mem_cq 1 2 (by norm_num)).1; unfold Lo HALF; simpa using this
  have v1 : 0 ≤ 1 + w * (1 / 4) := by have := mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 4); linarith
  have v2 : 0 ≤ 1 + w * (1 / 3) * (1 + w * (1 / 4)) := by
    have := mul_nonneg (mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 3)) v1; linarith
  have v3 : 0 ≤ 1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4))) := by
    have := mul_nonneg (mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 2)) v2; linarith
  have hp1 := lo_add mem_ONE.1 (lo_mul hw0 (by norm_num) hY hq4)
  have hp2 := lo_add mem_ONE.1 (lo_mul (mul_nonneg hw0 (by norm_num)) v1 (lo_mul hw0 (by norm_num) hY hq3) hp1)
  have hp3 := lo_add mem_ONE.1 (lo_mul (mul_nonneg hw0 (by norm_num)) v2 (lo_mul hw0 (by norm_num) hY hq2) hp2)
  have hp := lo_add mem_ONE.1 (lo_mul hw0 v3 hY hp3)
  have := P4_le_exp w hw0
  unfold Lo at hp
  calc _ ≤ (1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4))))) * D := hp
    _ ≤ Real.exp w * D := mul_le_mul_of_nonneg_right this hD.le
    _ = D * Real.exp w := mul_comm _ _
set_option maxHeartbeats 2000000 in
lemma expneg_tail (z r y : ℕ) (p : I) (hpD : D ≤ p.1) (hpe : (p.1 : ℝ) ≤ D * Real.exp ((y : ℝ) / D)) (hyz : y * 2 ^ r ≤ z) :
    D * Real.exp (-((z : ℝ) / D)) ≤ (sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1) : ℝ) := by
  have hD := D_pos
  have hpos : (0 : ℝ) < p.1 := by have := D_posN; exact_mod_cast (lt_of_lt_of_le this hpD)
  have hpN : 0 < p.1 := by exact_mod_cast hpos
  set w : ℝ := (y : ℝ) / D with hw
  have hh0 : D * Real.exp (-w) ≤ ((Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1 : ℕ) : ℝ) := by
    have hc := le_ceil_div (D * D) p.1 hpN
    calc D * Real.exp (-w) = ((D : ℝ) * D) / (D * Real.exp w) := by rw [Real.exp_neg]; field_simp
      _ ≤ ((D : ℝ) * D) / p.1 := div_le_div_of_nonneg_left (by positivity) hpos hpe
      _ = ((D * D : ℕ) : ℝ) / p.1 := by push_cast; ring
      _ ≤ _ := hc
  have hfin := sqUp_ge r _ (-w) hh0
  have hy2 : (y : ℝ) * 2 ^ r ≤ z := by exact_mod_cast hyz
  calc D * Real.exp (-((z : ℝ) / D)) ≤ D * Real.exp (2 ^ r * -w) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.exp_le_exp.mpr
        have : (2 : ℝ) ^ r * w ≤ (z : ℝ) / D := by
          rw [hw]
          calc (2 : ℝ) ^ r * ((y : ℝ) / D) = ((y : ℝ) * 2 ^ r) / D := by ring
            _ ≤ (z : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hy2
        linarith
    _ ≤ _ := hfin
set_option maxHeartbeats 2000000 in
lemma expnegUp_ge (z : ℕ) : D * Real.exp (-((z : ℝ) / D)) ≤ (expnegUp z : ℝ) := by
  have hD := D_pos
  unfold expnegUp
  split
  · rename_i h
    have h' : 45 * D ≤ z := by simpa [Nat.mul_eq] using Nat.le_of_ble_eq_true h
    have hz : (45 : ℝ) ≤ (z : ℝ) / D := by
      rw [le_div_iff₀ hD]; exact_mod_cast h'
    calc D * Real.exp (-((z : ℝ) / D)) ≤ D * Real.exp (-45) := by
          apply mul_le_mul_of_nonneg_left _ hD.le; apply Real.exp_le_exp.mpr; linarith
      _ = D / Real.exp 45 := by rw [Real.exp_neg]; ring
      _ ≤ D / 2 ^ 64 := by
          first
            | exact div_le_div_of_nonneg_left hD.le (by positivity) exp45
            | (rw [div_le_div_iff₀ (Real.exp_pos 45) (by positivity)]; nlinarith [exp45])
      _ = ((1 : ℕ) : ℝ) := by rw [D_eq]; norm_num
  · dsimp only
    have hb := p4_bounds (Nat.shiftRight z (rOf 80 z 0))
    exact expneg_tail z (rOf 80 z 0) (Nat.shiftRight z (rOf 80 z 0))
      (iadd ONE (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) (iadd ONE (imul (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) HALF)
        (iadd ONE (imul (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) I3) (iadd ONE (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) QUARTER))))))))
      hb.1 hb.2 (shiftR_mul_le z _)
noncomputable def Tn (k : ℕ) (w : ℝ) : ℝ := ∑ i ∈ Finset.range k, (-1) ^ i * w ^ i / (i.factorial : ℝ)
set_option maxHeartbeats 2000000 in
lemma Tn_succ (k : ℕ) (w : ℝ) : Tn (k + 1) w = Tn k w + (-1) ^ k * w ^ k / (k.factorial : ℝ) := by
  simp only [Tn]; rw [Finset.sum_range_succ]
set_option maxHeartbeats 2000000 in
lemma hasDerivAt_Tn (k : ℕ) (w : ℝ) : HasDerivAt (Tn (k + 1)) (-(Tn k w)) w := by
  induction k with
  | zero =>
    have e1 : Tn (0 + 1) = fun _ => (1 : ℝ) := by funext v; simp [Tn]
    have e0 : Tn 0 w = 0 := by simp [Tn]
    rw [e1, e0, neg_zero]
    exact hasDerivAt_const w (1 : ℝ)
  | succ k ih =>
    have e : Tn (k + 1 + 1) = fun v => Tn (k + 1) v + ((-1) ^ (k + 1) / ((k + 1).factorial : ℝ)) * v ^ (k + 1) := by
      funext v; rw [Tn_succ]; ring
    rw [e]
    have hp := (hasDerivAt_pow (k + 1) w).const_mul ((-1) ^ (k + 1) / ((k + 1).factorial : ℝ))
    have hs := ih.add hp
    apply hs.congr_deriv
    rw [Tn_succ, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
set_option maxHeartbeats 2000000 in
lemma alt_exp (k : ℕ) : ∀ w : ℝ, 0 ≤ w → 0 ≤ (-1) ^ k * (Real.exp (-w) - Tn k w) := by
  induction k with
  | zero =>
    intro w _
    simp only [Tn, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact (Real.exp_pos _).le
  | succ k ih =>
    have hder : ∀ w, HasDerivAt (fun w => (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w))
        ((-1) ^ k * (Real.exp (-w) - Tn k w)) w := by
      intro w
      have h1 : HasDerivAt (fun w => Real.exp (-w)) (Real.exp (-w) * (-1)) w := (hasDerivAt_neg w).exp
      have h2 := (h1.sub (hasDerivAt_Tn k w)).const_mul ((-1 : ℝ) ^ (k + 1))
      exact h2.congr_deriv (by ring)
    have hmono : MonotoneOn (fun w => (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hder x).continuousAt.continuousWithinAt
      · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hder x).deriv]
        exact ih x (Set.mem_Ioi.mp hx).le
    intro w hw
    have h0 : (-1 : ℝ) ^ (k + 1) * (Real.exp (-0) - Tn (k + 1) 0) = 0 := by
      have : Tn (k + 1) 0 = 1 := by
        simp only [Tn]; rw [Finset.sum_range_succ']; simp
      rw [this, neg_zero, Real.exp_zero, sub_self, mul_zero]
    have h : (-1 : ℝ) ^ (k + 1) * (Real.exp (-0) - Tn (k + 1) 0) ≤ (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w) :=
      hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    rw [h0] at h
    exact h
set_option maxHeartbeats 2000000 in
lemma Tn8_le (w : ℝ) (hw : 0 ≤ w) : Tn 8 w ≤ Real.exp (-w) := by
  have := alt_exp 8 w hw
  norm_num at this
  linarith
set_option maxHeartbeats 2000000 in
lemma rOf_spec (x : ℕ) : ∀ (f r0 : ℕ), x ≤ Nat.shiftLeft (Nat.shiftRight D 2) (rOf f x r0) ∨ rOf f x r0 = r0 + f := by
  intro f
  induction f with
  | zero => intro r0; right; rfl
  | succ f ih =>
    intro r0
    have e : rOf (f + 1) x r0 = if Nat.ble x (Nat.shiftLeft (Nat.shiftRight D 2) r0) then r0 else rOf f x (Nat.add r0 1) := rfl
    rw [e]
    split
    · rename_i h; left; exact Nat.le_of_ble_eq_true h
    · rcases ih (Nat.add r0 1) with h | h
      · left; exact h
      · right; rw [h]; show r0 + 1 + f = r0 + (f + 1); omega
set_option maxHeartbeats 2000000 in
lemma shiftR_D2 : Nat.shiftRight D 2 = 2 ^ 62 := by
  first
    | rfl
    | (rw [show Nat.shiftRight D 2 = D / 2 ^ 2 from Nat.shiftRight_eq_div_pow D 2, D_eqN]; norm_num)
set_option maxHeartbeats 2000000 in
lemma expHiAux_bd (y : ℕ) (w : ℝ) (hw0 : 0 ≤ w) (hy : (y : ℝ) = w * D) :
    ∀ (f j : ℕ) (t : I) (ev od : ℕ), 1 ≤ j → Mem (w ^ (j - 1) / ((j - 1).factorial : ℝ)) t →
      ((expHiAux f j (y, y) t ev od).1 : ℝ) - (expHiAux f j (y, y) t ev od).2 ≤
        (ev : ℝ) - od + D * ∑ i ∈ Finset.Ico j (j + f), (-w) ^ i / (i.factorial : ℝ) := by
  have hD := D_pos
  intro f
  induction f with
  | zero => intro j t ev od _ _; simp [expHiAux]
  | succ f ih =>
    intro j t ev od hj ht
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hY : Mem w (y, y) := by
      show (y : ℝ) ≤ w * D ∧ w * D ≤ y
      rw [hy]; exact ⟨le_rfl, le_rfl⟩
    have hc : Mem (1 / ((j' : ℝ) + 1)) (cq 1 (j' + 1)) := by
      have := mem_cq 1 (j' + 1) (Nat.succ_pos j'); push_cast at this; simpa using this
    have hjf : (0 : ℝ) ≤ w ^ j' / (j'.factorial : ℝ) := by positivity
    simp only [Nat.add_sub_cancel] at ht
    have ht2 : Mem (w ^ (j' + 1) / ((j' + 1).factorial : ℝ)) (imul (imul t (y, y)) (cq 1 (j' + 1))) := by
      have h := mem_mul (mul_nonneg hjf hw0) (by positivity) (mem_mul hjf hw0 ht hY) hc
      have e : w ^ j' / (j'.factorial : ℝ) * w * (1 / ((j' : ℝ) + 1)) = w ^ (j' + 1) / ((j' + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast
        have : (j'.factorial : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rwa [e] at h
    have hsplit : ∑ i ∈ Finset.Ico (j' + 1) (j' + 1 + (f + 1)), (-w) ^ i / (i.factorial : ℝ) =
        (-w) ^ (j' + 1) / ((j' + 1).factorial : ℝ) + ∑ i ∈ Finset.Ico (j' + 1 + 1) (j' + 1 + 1 + f), (-w) ^ i / (i.factorial : ℝ) := by
      rw [show j' + 1 + (f + 1) = j' + 1 + 1 + f by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have e : expHiAux (f + 1) (j' + 1) (y, y) t ev od =
        (if Nat.beq (Nat.mod (j' + 1) 2) 0 = true then
            expHiAux f (Nat.add (j' + 1) 1) (y, y) (imul (imul t (y, y)) (cq 1 (j' + 1))) (Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1) od
         else expHiAux f (Nat.add (j' + 1) 1) (y, y) (imul (imul t (y, y)) (cq 1 (j' + 1))) ev (Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2)) := rfl
    rw [e, hsplit]
    have hjj : 1 ≤ Nat.add (j' + 1) 1 := by show 1 ≤ j' + 1 + 1; omega
    have ht2' : Mem (w ^ (Nat.add (j' + 1) 1 - 1) / ((Nat.add (j' + 1) 1 - 1).factorial : ℝ)) (imul (imul t (y, y)) (cq 1 (j' + 1))) := by
      have e2 : Nat.add (j' + 1) 1 - 1 = j' + 1 := by show j' + 1 + 1 - 1 = j' + 1; omega
      rw [e2]; exact ht2
    rcases Nat.even_or_odd (j' + 1) with hE | hO
    · have hcnd : Nat.beq (Nat.mod (j' + 1) 2) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.even_iff.mp hE
      rw [if_pos hcnd]
      have h := ih (Nat.add (j' + 1) 1) _ (Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1) od hjj ht2'
      have e3 : Nat.add (j' + 1) 1 = j' + 1 + 1 := rfl
      rw [e3] at h ⊢
      rw [hE.neg_pow]
      have hl : ((imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℝ) ≤ w ^ (j' + 1) / ((j' + 1).factorial : ℝ) * D := ht2.1
      have hcast : ((Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℕ) : ℝ) = (ev : ℝ) + (imul (imul t (y, y)) (cq 1 (j' + 1))).1 := by
        show ((ev + (imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℕ) : ℝ) = _; push_cast; ring
      rw [hcast] at h
      linarith
    · have h1 : (j' + 1) % 2 = 1 := Nat.odd_iff.mp hO
      have hcnd : ¬ (Nat.beq (Nat.mod (j' + 1) 2) 0 = true) := by
        rw [Nat.beq_eq]; intro h; have h' : (j' + 1) % 2 = 0 := h; omega
      rw [if_neg hcnd]
      have h := ih (Nat.add (j' + 1) 1) _ ev (Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2) hjj ht2'
      have e3 : Nat.add (j' + 1) 1 = j' + 1 + 1 := rfl
      rw [e3] at h ⊢
      rw [hO.neg_pow]
      have hu : w ^ (j' + 1) / ((j' + 1).factorial : ℝ) * D ≤ ((imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℝ) := ht2.2
      have hcast : ((Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℕ) : ℝ) = (od : ℝ) + (imul (imul t (y, y)) (cq 1 (j' + 1))).2 := by
        show ((od + (imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℕ) : ℝ) = _; push_cast; ring
      rw [hcast] at h
      have hneg : (-(w ^ (j' + 1))) / ((j' + 1).factorial : ℝ) = -(w ^ (j' + 1) / ((j' + 1).factorial : ℝ)) := by ring
      rw [hneg]
      linarith
set_option maxHeartbeats 2000000 in
lemma g_mono {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a - c / a ≤ b - c / b := by
  have : c / b ≤ c / a := div_le_div_of_nonneg_left hc ha hab
  linarith
set_option maxHeartbeats 2000000 in
lemma exphi_tail (x r y : ℕ) (e : ℕ × ℕ) (hyx : x ≤ y * 2 ^ r) (hy62 : y ≤ 2 ^ 62)
    (hb : (e.1 : ℝ) - e.2 ≤ D * Tn 8 ((y : ℝ) / D)) :
    D * Real.exp ((x : ℝ) / D) ≤
      (sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub (max (Nat.sub e.1 e.2) 1) 1)) (max (Nat.sub e.1 e.2) 1)) : ℝ) := by
  have hD := D_pos
  set w : ℝ := (y : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hw4 : w ≤ 1 / 4 := by
    rw [hw, div_le_iff₀ hD, D_eq]
    have : (y : ℝ) ≤ 2 ^ 62 := by exact_mod_cast hy62
    linarith
  have hE := Tn8_le w hw0
  have hexp1 : 1 ≤ D * Real.exp (-w) := by
    have h1 : 1 - w ≤ Real.exp (-w) := by have := Real.add_one_le_exp (-w); linarith
    rw [D_eq]
    first | linarith | nlinarith
  have hL : ((max (Nat.sub e.1 e.2) 1 : ℕ) : ℝ) ≤ D * Real.exp (-w) := by
    rw [Nat.cast_max]
    apply max_le _ (by simpa using hexp1)
    rcases le_total e.2 e.1 with h | h
    · rw [Nat.sub_eq, Nat.cast_sub h]
      have : D * Tn 8 w ≤ D * Real.exp (-w) := mul_le_mul_of_nonneg_left hE hD.le
      linarith
    · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      positivity
  generalize hLd : max (Nat.sub e.1 e.2) 1 = L at hL ⊢
  have hL1 : 1 ≤ L := by rw [← hLd]; exact le_max_right _ _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hh0 : D * Real.exp w ≤ ((Nat.div (Nat.add (Nat.mul D D) (Nat.sub L 1)) L : ℕ) : ℝ) := by
    have hc := le_ceil_div (D * D) L (by omega)
    calc D * Real.exp w = ((D : ℝ) * D) / (D * Real.exp (-w)) := by rw [Real.exp_neg]; field_simp
      _ ≤ ((D : ℝ) * D) / L := div_le_div_of_nonneg_left (by positivity) hLpos hL
      _ = ((D * D : ℕ) : ℝ) / L := by push_cast; ring
      _ ≤ _ := hc
  have hfin := sqUp_ge r _ w hh0
  calc D * Real.exp ((x : ℝ) / D) ≤ D * Real.exp (2 ^ r * w) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.exp_le_exp.mpr
        rw [hw]
        have : (x : ℝ) ≤ y * 2 ^ r := by exact_mod_cast hyx
        calc (x : ℝ) / D ≤ ((y : ℝ) * 2 ^ r) / D := by rw [div_le_div_iff_of_pos_right hD]; exact this
          _ = 2 ^ r * ((y : ℝ) / D) := by ring
    _ ≤ _ := hfin
set_option maxHeartbeats 2000000 in
lemma ceil80_lt (x : ℕ) (hx : x ≤ 2 ^ 140) : x + 2 ^ 80 - 1 < Nat.succ (2 ^ 62) * 2 ^ 80 := by
  have h1 : x + 2 ^ 80 - 1 ≤ x + 2 ^ 80 := Nat.sub_le _ _
  have h2 : x + 2 ^ 80 ≤ 2 ^ 140 + 2 ^ 80 := Nat.add_le_add_right hx _
  have h3 : 2 ^ 140 + 2 ^ 80 < Nat.succ (2 ^ 62) * 2 ^ 80 := by norm_num
  exact lt_of_le_of_lt (le_trans h1 h2) h3
set_option maxHeartbeats 2000000 in
lemma expHi_ge (x : ℕ) (hx : x ≤ 2 ^ 140) : D * Real.exp ((x : ℝ) / D) ≤ (expHi x : ℝ) := by
  have hD := D_pos
  unfold expHi
  dsimp only
  have hrs := rOf_spec x 80 0
  generalize hr : rOf 80 x 0 = r at hrs ⊢
  rw [shiftR_D2] at hrs
  have hP : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hyd : Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r = (x + 2 ^ r - 1) / 2 ^ r := by
    show (x + (1 <<< r) - 1) >>> r = (x + 2 ^ r - 1) / 2 ^ r
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  generalize hy : Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r = y at hyd ⊢
  have hyx : x ≤ y * 2 ^ r := by
    rw [hyd]
    have h1 := Nat.div_add_mod (x + 2 ^ r - 1) (2 ^ r)
    have h2 := Nat.mod_lt (x + 2 ^ r - 1) (show 0 < 2 ^ r by positivity)
    rw [Nat.mul_comm]
    generalize 2 ^ r * ((x + 2 ^ r - 1) / 2 ^ r) = t at h1 ⊢
    generalize (x + 2 ^ r - 1) % 2 ^ r = q at h1 h2
    generalize 2 ^ r = P at h1 h2 hP ⊢
    omega
  have hy62 : y ≤ 2 ^ 62 := by
    rw [hyd]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rcases hrs with h | h
    · have e1 : Nat.shiftLeft (2 ^ 62) r = 2 ^ 62 * 2 ^ r := Nat.shiftLeft_eq _ _
      rw [e1] at h
      rw [Nat.succ_mul]
      generalize 2 ^ 62 * 2 ^ r = Q at h ⊢
      generalize 2 ^ r = P at h hP ⊢
      omega
    · have h80 : r = 80 := by omega
      subst h80
      exact ceil80_lt x hx
  have hw0 : (0 : ℝ) ≤ (y : ℝ) / D := by positivity
  have hyw : (y : ℝ) = (y : ℝ) / D * D := by rw [div_mul_cancel₀ _ hD.ne']
  have hb := expHiAux_bd y ((y : ℝ) / D) hw0 hyw 7 1 ONE D 0 le_rfl (by simpa using mem_ONE)
  have hT : D * Tn 8 ((y : ℝ) / D) = (D : ℝ) + D * ∑ i ∈ Finset.Ico 1 (1 + 7), (-((y : ℝ) / D)) ^ i / (i.factorial : ℝ) := by
    have hs : Tn 8 ((y : ℝ) / D) = ∑ i ∈ Finset.range 8, (-((y : ℝ) / D)) ^ i / (i.factorial : ℝ) := by
      unfold Tn; exact Finset.sum_congr rfl (fun i _ => by rw [neg_pow ((y : ℝ) / D)])
    rw [hs, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 8)]
    simp only [Nat.reduceAdd, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have hb2 : ((expHiAux 7 1 (y, y) ONE D 0).1 : ℝ) - (expHiAux 7 1 (y, y) ONE D 0).2 ≤ D * Tn 8 ((y : ℝ) / D) := by
    push_cast at hb; linarith
  exact exphi_tail x r y (expHiAux 7 1 (y, y) ONE D 0) hyx hy62 hb2
set_option maxHeartbeats 2000000 in
lemma sinhK_mem (un ud : ℕ) (hud : 0 < ud) (hx : un * D ≤ 2 ^ 141 * ud) :
    Mem (Real.sinh ((un : ℝ) / ud / 2)) (sinhK un ud) := by
  have hD := D_pos
  have hud' : (0 : ℝ) < ud := by exact_mod_cast hud
  set v : ℝ := (un : ℝ) / ud / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hsinh : 2 * D * Real.sinh v = D * Real.exp v - D * Real.exp (-v) := by rw [Real.sinh_eq]; ring
  have hsh0 : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.mpr hv0
  have h2D : 0 ≤ 2 * D * Real.sinh v := by have := mul_nonneg hD.le hsh0; linarith
  have hDe : (D : ℝ) * D / (D * Real.exp v) = D * Real.exp (-v) := by rw [Real.exp_neg]; field_simp
  unfold sinhK
  dsimp only
  have h2ud : 0 < 2 * ud := by omega
  have hxlv : ((Nat.div (Nat.mul un D) (Nat.mul 2 ud) : ℕ) : ℝ) / D ≤ v := by
    have : ((Nat.div (Nat.mul un D) (Nat.mul 2 ud) : ℕ) : ℝ) ≤ ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := Nat.cast_div_le
    rw [div_le_iff₀ hD, hv]
    calc _ ≤ ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := this
      _ = (un : ℝ) / ud / 2 * D := by push_cast; field_simp
  have hxhv : v ≤ ((Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) : ℕ) : ℝ) / D := by
    have := le_ceil_div (un * D) (2 * ud) h2ud
    rw [le_div_iff₀ hD, hv]
    calc (un : ℝ) / ud / 2 * D = ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := this
  have hxh140 : Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) ≤ 2 ^ 140 := by
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    show (un * D + (2 * ud - 1)) / (2 * ud) ≤ 2 ^ 140
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul h2ud]
    have e1 : Nat.succ (2 ^ 140) * (2 * ud) = 2 ^ 141 * ud + 2 * ud := by ring
    rw [e1]
    generalize un * D = A at hx ⊢
    generalize 2 ^ 141 * ud = B at hx ⊢
    omega
  generalize Nat.div (Nat.mul un D) (Nat.mul 2 ud) = xl at hxlv ⊢
  generalize Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) = xh at hxhv hxh140 ⊢
  have hEl' : (expLo xl : ℝ) ≤ D * Real.exp v :=
    le_trans (expLo_le xl) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxlv) hD.le)
  have hEh' : D * Real.exp v ≤ (expHi xh : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxhv) hD.le) (expHi_ge xh hxh140)
  generalize expLo xl = El at hEl' ⊢
  generalize expHi xh = Eh at hEh' ⊢
  refine ⟨?_, ?_⟩
  · show ((Nat.div (Nat.sub El (Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El)) 2 : ℕ) : ℝ) ≤ Real.sinh v * D
    generalize hc : Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El = c
    have key : ((Nat.sub El c : ℕ) : ℝ) ≤ 2 * D * Real.sinh v := by
      rcases le_total El c with h | h
      · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact h2D
      · rcases Nat.eq_zero_or_pos El with h0 | hpos
        · rw [Nat.sub_eq, h0, Nat.zero_sub, Nat.cast_zero]; exact h2D
        · rw [Nat.sub_eq, Nat.cast_sub h]
          have hEp : (0 : ℝ) < El := by exact_mod_cast hpos
          have hcge : (D : ℝ) * D / El ≤ c := by
            have := le_ceil_div (D * D) El hpos
            rw [← hc]; push_cast at this; exact this
          have hg := g_mono hEp hEl' (by positivity : (0 : ℝ) ≤ D * D)
          rw [hDe] at hg
          linarith
    calc ((Nat.div (Nat.sub El c) 2 : ℕ) : ℝ) ≤ ((Nat.sub El c : ℕ) : ℝ) / 2 := Nat.cast_div_le
      _ ≤ 2 * D * Real.sinh v / 2 := by linarith
      _ = Real.sinh v * D := by ring
  · show Real.sinh v * D ≤ ((Nat.div (Nat.add (Nat.sub Eh (Nat.div (Nat.mul D D) Eh)) 1) 2 : ℕ) : ℝ)
    have hEp : (0 : ℝ) < Eh := lt_of_lt_of_le (by positivity) hEh'
    have hfl : ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) ≤ (D : ℝ) * D / Eh := by
      have := (Nat.cast_div_le : ((D * D / Eh : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) / Eh); push_cast at this; exact this
    have hg := g_mono (by positivity) hEh' (by positivity : (0 : ℝ) ≤ D * D)
    rw [hDe] at hg
    have hsub : (Eh : ℝ) - ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) ≤ ((Nat.sub Eh (Nat.div (Nat.mul D D) Eh) : ℕ) : ℝ) := by
      rcases le_total (Nat.div (Nat.mul D D) Eh) Eh with h | h
      · rw [Nat.sub_eq, Nat.cast_sub h]
      · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (Eh : ℝ) ≤ ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    generalize Nat.sub Eh (Nat.div (Nat.mul D D) Eh) = N at hsub ⊢
    have hN : (N : ℝ) / 2 ≤ ((Nat.div (Nat.add N 1) 2 : ℕ) : ℝ) := by
      have h3 : N ≤ 2 * ((N + 1) / 2) := by omega
      have h4 : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h3
      have e4 : ((Nat.div (Nat.add N 1) 2 : ℕ) : ℝ) = (((N + 1) / 2 : ℕ) : ℝ) := rfl
      rw [e4]; linarith
    calc Real.sinh v * D = (D * Real.exp v - D * Real.exp (-v)) / 2 := by linarith
      _ ≤ ((Eh : ℝ) - D * D / Eh) / 2 := by linarith
      _ ≤ (N : ℝ) / 2 := by linarith
      _ ≤ _ := hN
noncomputable def s1f (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)
noncomputable def skf (s κ : ℝ) : ℝ := Real.sqrt (1 + s ^ 2 * κ ^ 2)
noncomputable def nf (s κ : ℝ) : ℝ := s * (1 - κ ^ 2) / (s1f s + skf s κ)
noncomputable def iRf (s κ : ℝ) : ℝ := s / skf s κ
noncomputable def isk2f (s κ : ℝ) : ℝ := 1 / (1 + s ^ 2 * κ ^ 2)
noncomputable def Ytf (m s κ : ℝ) : ℝ := nf s κ * (m * (1 / 2) + isk2f s κ * (1 / 4))
noncomputable def ef (m s κ : ℝ) : ℝ := 2 / 25 * (iRf s κ * (1 / m))
set_option maxHeartbeats 2000000 in
lemma s1f_pos (s : ℝ) : 0 < s1f s := Real.sqrt_pos.mpr (by positivity)
set_option maxHeartbeats 2000000 in
lemma skf_pos (s κ : ℝ) : 0 < skf s κ := Real.sqrt_pos.mpr (by positivity)
set_option maxHeartbeats 2000000 in
lemma nf_nonneg (s κ : ℝ) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : 0 ≤ nf s κ := by
  unfold nf
  exact div_nonneg (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)).le
set_option maxHeartbeats 2000000 in
lemma lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by rw [Nat.blt_eq] at h; exact h
set_option maxHeartbeats 2000000 in
lemma sqrt_inv_sq_add (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) : Real.sqrt (1 / s ^ 2 + x) = Real.sqrt (1 + s ^ 2 * x) / s := by
  have e : 1 / s ^ 2 + x = (1 + s ^ 2 * x) / s ^ 2 := by field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]
set_option maxHeartbeats 2000000 in
lemma mem_inv {y : ℝ} {b : I} (hy0 : 0 < y) (hb : 0 < b.1) (hy : Mem y b) : Mem (1 / y) (iinv b) :=
  mem_div zero_le_one hy0 hb mem_ONE hy
set_option maxHeartbeats 2000000 in
lemma mem_sq {x : ℝ} {a : I} (hx0 : 0 ≤ x) (hx : Mem x a) : Mem (x ^ 2) (imul a a) := by
  rw [sq]; exact mem_mul hx0 hx0 hx hx
set_option maxHeartbeats 2000000 in
lemma mem_one_add {x : ℝ} {a : I} (hx : Mem x a) : Mem (1 + x) (iadd ONE a) := mem_add mem_ONE hx
set_option maxHeartbeats 2000000 in
lemma mem_HALF : Mem (1 / 2) HALF := by have := mem_cq 1 2 (by norm_num); unfold HALF; simpa using this
set_option maxHeartbeats 2000000 in
lemma mem_QUARTER : Mem (1 / 4) QUARTER := by have := mem_cq 1 4 (by norm_num); unfold QUARTER; simpa using this
set_option maxHeartbeats 2000000 in
lemma mem_C008 : Mem (2 / 25) C008 := by have := mem_cq 2 25 (by norm_num); unfold C008; simpa using this
set_option maxHeartbeats 2000000 in
lemma one_add_lo (x : I) : 0 < (iadd ONE x).1 := by
  show 0 < D + x.1; have := D_posN; omega
def HOK (s : ℝ) (H : I × I × I) : Prop :=
  Mem (s ^ 2) H.2.2 ∧ (0 < H.1.1 → 0 < s ∧ Mem (1 / s ^ 2) H.1 ∧ Mem (Real.sqrt (1 + 1 / s ^ 2)) H.2.1)
set_option maxHeartbeats 2000000 in
lemma hoist_ok {s : ℝ} {S : I} (hs : 0 ≤ s) (hS : Mem s S) : HOK s (hoist S) := by
  have hD := D_pos
  have hs2 : Mem (s ^ 2) (imul S S) := mem_sq hs hS
  unfold hoist
  dsimp only
  split
  · rename_i h
    have hS1 : 0 < S.1 := lt_of_blt h
    have hsp : 0 < s := by
      have h1 : (0 : ℝ) < S.1 := by exact_mod_cast hS1
      have h2 := hS.1
      by_contra hc; push_neg at hc
      have : s * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hD.le
      linarith
    have hA : Mem (1 / s) (iinv S) := mem_inv hsp hS1 hS
    have hA2 : Mem (1 / s ^ 2) (imul (iinv S) (iinv S)) := by
      have := mem_sq (div_pos one_pos hsp).le hA; rwa [div_pow, one_pow] at this
    refine ⟨hs2, fun _ => ⟨hsp, hA2, ?_⟩⟩
    exact mem_sqrt (by positivity) (mem_one_add hA2)
  · exact ⟨hs2, fun h => absurd h (lt_irrefl 0)⟩
def prof2T (S K : I) (H : I × I × I) : I × I × I :=
  let k2 := imul K K; let om := isub ONE k2
  if Nat.blt 0 H.1.1 then
      (let R := isq (iadd H.1 k2); (idiv om (iadd H.2.1 R), iinv R, (0, 0)))
    else (let sk := isq (iadd ONE (imul H.2.2 k2)); let s1 := isq (iadd ONE H.2.2); (idiv (imul S om) (iadd s1 sk), idiv S sk, sk))
set_option maxHeartbeats 2000000 in
lemma prof2_eq (S K M iM : I) (H : I × I × I) : prof2 S K M iM H =
    ((prof2T S K H).1, (prof2T S K H).2.1, iinv (iadd ONE (imul H.2.2 (imul K K))),
     imul (prof2T S K H).1 (iadd (imul M HALF) (imul (iinv (iadd ONE (imul H.2.2 (imul K K)))) QUARTER)),
     imul C008 (imul (prof2T S K H).2.1 iM), (prof2T S K H).2.2) := rfl
set_option maxHeartbeats 2000000 in
lemma prof2T_mem {s κ : ℝ} {S K : I} {H : I × I × I} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s S) (hK : Mem κ K) (hH : HOK s H) :
    Mem (nf s κ) (prof2T S K H).1 ∧ Mem (iRf s κ) (prof2T S K H).2.1 := by
  have hD := D_pos
  have hk2 : Mem (κ ^ 2) (imul K K) := mem_sq hκ0 hK
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul K K)) := mem_sub' hκ2 mem_ONE hk2
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul H.2.2 (imul K K)))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
  have hs1 : Mem (s1f s) (isq (iadd ONE H.2.2)) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hH.1)
  unfold prof2T
  dsimp only
  split
  · rename_i h
    have hA := hH.2 (lt_of_blt h)
    obtain ⟨hsp, hA2, hc⟩ := hA
    have hR : Mem (Real.sqrt (1 / s ^ 2 + κ ^ 2)) (isq (iadd H.1 (imul K K))) :=
      mem_sqrt (by positivity) (mem_add hA2 hk2)
    have hRlo : 0 < (isq (iadd H.1 (imul K K))).1 := by
      show 0 < isqrt (Nat.mul (Nat.add H.1.1 (imul K K).1) D)
      have h1 := D_posN; have h2 := lt_of_blt h
      have h3 : 1 ≤ Nat.mul (Nat.add H.1.1 (imul K K).1) D := by
        rw [Nat.mul_eq, Nat.add_eq]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact one_le_isqrt _ h3
    have eR : Real.sqrt (1 / s ^ 2 + κ ^ 2) = skf s κ / s := by
      unfold skf; rw [sqrt_inv_sq_add s (κ ^ 2) hsp (by positivity)]
    have ec : Real.sqrt (1 + 1 / s ^ 2) = s1f s / s := by
      unfold s1f; rw [add_comm, sqrt_inv_sq_add s 1 hsp zero_le_one, mul_one]
    rw [eR] at hR
    rw [ec] at hc
    have hRpos : 0 < skf s κ / s := div_pos (skf_pos s κ) hsp
    have hsum : Mem (s1f s / s + skf s κ / s) (iadd H.2.1 (isq (iadd H.1 (imul K K)))) := mem_add hc hR
    have hsumlo : 0 < (iadd H.2.1 (isq (iadd H.1 (imul K K)))).1 := by
      show 0 < H.2.1.1 + (isq (iadd H.1 (imul K K))).1; omega
    have hn := mem_div (by linarith) (add_pos (div_pos (s1f_pos s) hsp) (div_pos (skf_pos s κ) hsp)) hsumlo hom hsum
    have hiR := mem_inv hRpos hRlo hR
    have en : (1 - κ ^ 2) / (s1f s / s + skf s κ / s) = nf s κ := by
      unfold nf; rw [← add_div, div_div_eq_mul_div]; ring
    have eiR : 1 / (skf s κ / s) = iRf s κ := by unfold iRf; rw [one_div_div]
    rw [en] at hn; rw [eiR] at hiR
    exact ⟨hn, hiR⟩
  · have hsklo : 0 < (isq (iadd ONE (imul H.2.2 (imul K K)))).1 := lt_of_lt_of_le D_posN (D_le_isq_one_add _)
    have hsum : Mem (s1f s + skf s κ) (iadd (isq (iadd ONE H.2.2)) (isq (iadd ONE (imul H.2.2 (imul K K))))) := mem_add hs1 hsk
    have hsumlo : 0 < (iadd (isq (iadd ONE H.2.2)) (isq (iadd ONE (imul H.2.2 (imul K K))))).1 := by
      have := D_le_isq_one_add H.2.2
      show 0 < (isq (iadd ONE H.2.2)).1 + (isq (iadd ONE (imul H.2.2 (imul K K)))).1
      have := D_posN; omega
    have hn := mem_div (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)) hsumlo
      (mem_mul hs (by linarith) hS hom) hsum
    have hiR := mem_div hs (skf_pos s κ) hsklo hS hsk
    exact ⟨hn, hiR⟩
set_option maxHeartbeats 2000000 in
lemma prof2_mem {s κ m : ℝ} {S K M iM : I} {H : I × I × I} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s S) (hK : Mem κ K) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H) :
    Mem (nf s κ) (prof2 S K M iM H).1 ∧ Mem (iRf s κ) (prof2 S K M iM H).2.1 ∧
    Mem (isk2f s κ) (prof2 S K M iM H).2.2.1 ∧ Mem (Ytf m s κ) (prof2 S K M iM H).2.2.2.1 ∧
    Mem (ef m s κ) (prof2 S K M iM H).2.2.2.2.1 := by
  rw [prof2_eq]
  obtain ⟨hn, hiR⟩ := prof2T_mem hs hκ0 hκ1 hS hK hH
  have hk2 : Mem (κ ^ 2) (imul K K) := mem_sq hκ0 hK
  have hisk : Mem (isk2f s κ) (iinv (iadd ONE (imul H.2.2 (imul K K)))) := by
    unfold isk2f
    exact mem_inv (by positivity) (one_add_lo _) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hn0 := nf_nonneg s κ hs hκ2
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs (skf_pos s κ).le
  have hisk0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  refine ⟨hn, hiR, hisk, ?_, ?_⟩
  · unfold Ytf
    exact mem_mul hn0 (add_nonneg (mul_nonneg hm.le (by norm_num)) (mul_nonneg hisk0 (by norm_num))) hn
      (mem_add (mem_mul hm.le (by norm_num) hM mem_HALF) (mem_mul hisk0 (by norm_num) hisk mem_QUARTER))
  · unfold ef
    exact mem_mul (by norm_num) (mul_nonneg hiR0 (div_pos one_pos hm).le) mem_C008 (mem_mul hiR0 (div_pos one_pos hm).le hiR hiM)
set_option maxHeartbeats 2000000 in
lemma R_eq (s κ : ℝ) (hs : 0 < s) : Real.sqrt ((1 / s) ^ 2 + κ ^ 2) = skf s κ / s := by
  rw [div_pow, one_pow]; unfold skf; exact sqrt_inv_sq_add s (κ ^ 2) hs (by positivity)
set_option maxHeartbeats 2000000 in
lemma c_eq (s : ℝ) (hs : 0 < s) : Real.sqrt (1 + (1 / s) ^ 2) = s1f s / s := by
  rw [div_pow, one_pow, add_comm]; unfold s1f; rw [sqrt_inv_sq_add s 1 hs zero_le_one, mul_one]
set_option maxHeartbeats 2000000 in
lemma n_eq (s κ : ℝ) (hs : 0 < s) : Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2) = nf s κ := by
  rw [c_eq s hs, R_eq s κ hs]
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hsq1 : s1f s ^ 2 = 1 + s ^ 2 := by unfold s1f; rw [Real.sq_sqrt (by positivity)]
  have hsq2 : skf s κ ^ 2 = 1 + s ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have hp : s1f s + skf s κ ≠ 0 := (add_pos h1 h2).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hdiff : s1f s - skf s κ = s ^ 2 * (1 - κ ^ 2) / (s1f s + skf s κ) := by
    rw [eq_div_iff hp]; linear_combination hsq1 - hsq2
  calc s1f s / s - skf s κ / s = (s1f s - skf s κ) / s := by ring
    _ = s * (1 - κ ^ 2) / (s1f s + skf s κ) := by
      rw [hdiff]
      first | (field_simp; ring) | field_simp | (rw [div_div, eq_div_iff (mul_ne_zero hp hs0)]; field_simp; ring)
set_option maxHeartbeats 2000000 in
lemma isk_eq (s κ : ℝ) (hs : 0 < s) : (1 / s) ^ 2 / ((1 / s) ^ 2 + κ ^ 2) = isk2f s κ := by
  unfold isk2f
  have hs0 : s ≠ 0 := hs.ne'
  have hp : 1 + s ^ 2 * κ ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_pow]
  first | (field_simp; ring) | field_simp | (rw [div_eq_div_iff (by positivity) hp]; field_simp; ring)
set_option maxHeartbeats 2000000 in
lemma Y_eq (m s κ : ℝ) (hs : 0 < s) (hm : 0 < m) :
    m / 2 * ((Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) *
      (1 + (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + κ ^ 2)))) = Ytf m s κ := by
  rw [n_eq s κ hs]
  have h := isk_eq s κ hs
  have hm0 : m ≠ 0 := hm.ne'
  have hq : (1 / s) ^ 2 + κ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos (div_pos one_pos hs) 2) (sq_nonneg κ))
  have e : (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + κ ^ 2)) = isk2f s κ / (2 * m) := by
    rw [← h, div_div, mul_comm (2 * m)]
  rw [e]; unfold Ytf
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
lemma e_eq (m s κ : ℝ) (hs : 0 < s) (hm : 0 < m) :
    2 / 25 / (m * Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) = ef m s κ := by
  rw [R_eq s κ hs]; unfold ef iRf
  have := skf_pos s κ
  have hm0 : m ≠ 0 := hm.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hk0 : skf s κ ≠ 0 := this.ne'
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
lemma V_eq (m s κ : ℝ) (hs : 0 < s) :
    m * (1 / s) ^ 2 * (Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) / (4 * Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) + 2 / 25 =
      m * (1 - κ ^ 2) / (4 * (s1f s + skf s κ) * skf s κ) + 2 / 25 := by
  rw [n_eq s κ hs, R_eq s κ hs]; unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hs0 : s ≠ 0 := hs.ne'
  have hp : s1f s + skf s κ ≠ 0 := (add_pos h1 h2).ne'
  have hk0 : skf s κ ≠ 0 := h2.ne'
  first | (field_simp; ring) | field_simp | ring
noncomputable def n0f (s : ℝ) : ℝ := s / (s1f s + 1)
noncomputable def g0f (m s : ℝ) : ℝ := n0f s * (1 + 1 / 2 * (1 / m))
set_option maxHeartbeats 2000000 in
lemma n0f_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ n0f s := by
  unfold n0f; exact div_nonneg hs (by linarith [s1f_pos s])
set_option maxHeartbeats 2000000 in
lemma s1f_sq (s : ℝ) : s1f s ^ 2 = 1 + s ^ 2 := by unfold s1f; rw [Real.sq_sqrt (by positivity)]
set_option maxHeartbeats 2000000 in
lemma inv_s1_add (s : ℝ) (hs : 0 ≤ s) : 1 / (s1f s + s) = s1f s - s := by
  have h1 := s1f_pos s
  have hp : s1f s + s ≠ 0 := by linarith
  rw [div_eq_iff hp]
  linear_combination -(s1f_sq s)
set_option maxHeartbeats 2000000 in
lemma omn0_eq (s : ℝ) (hs : 0 ≤ s) : (1 + 1 / (s1f s + s)) / (s1f s + 1) = 1 - n0f s := by
  rw [inv_s1_add s hs]; unfold n0f
  have hp : s1f s + 1 ≠ 0 := by linarith [s1f_pos s]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hp]; ring
set_option maxHeartbeats 2000000 in
lemma n0parts_mem {s m : ℝ} {S M iM : I} (hs : 0 ≤ s) (hm : 0 < m) (hS : Mem s S) (hM : Mem m M) (hiM : Mem (1 / m) iM) :
    Mem (g0f m s) (n0parts S M iM).1 ∧ Mem (max (1 - g0f m s) 0) (n0parts S M iM).2.1 ∧ Mem (s1f s) (n0parts S M iM).2.2 := by
  have hD := D_pos
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul S S))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add (mem_sq hs hS))
  have hs1lo : D ≤ (isq (iadd ONE (imul S S))).1 := D_le_isq_one_add _
  have hn0 : Mem (n0f s) (if Nat.blt 0 S.1 = true then
      iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) := by
    split
    · rename_i h
      have hS1 : 0 < S.1 := lt_of_blt h
      have hsp : 0 < s := by
        have h1 : (0 : ℝ) < S.1 := by exact_mod_cast hS1
        have h2 := hS.1
        by_contra hc; push_neg at hc
        have : s * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hD.le
        linarith
      have hA : Mem (1 / s) (iinv S) := mem_inv hsp hS1 hS
      have hc : Mem (Real.sqrt (1 + (1 / s) ^ 2)) (isq (iadd ONE (imul (iinv S) (iinv S)))) :=
        mem_sqrt (by positivity) (mem_one_add (mem_sq (div_pos one_pos hsp).le hA))
      rw [c_eq s hsp] at hc
      have hsum := mem_add hc hA
      have hlo : 0 < (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)).1 := by
        have := D_le_isq_one_add (imul (iinv S) (iinv S)); have := D_posN
        show 0 < (isq (iadd ONE (imul (iinv S) (iinv S)))).1 + (iinv S).1; omega
      have h := mem_inv (add_pos (div_pos (s1f_pos s) hsp) (div_pos one_pos hsp)) hlo hsum
      have e : 1 / (s1f s / s + 1 / s) = n0f s := by
        unfold n0f; rw [← add_div, one_div_div]
      rwa [e] at h
    · have hlo : 0 < (iadd (isq (iadd ONE (imul S S))) ONE).1 := by
        have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + D; omega
      exact mem_div hs (by linarith [s1f_pos s]) hlo hS (mem_add hs1 mem_ONE)
  have hh : Mem (1 / 2 * (1 / m)) (imul HALF iM) := mem_mul (by norm_num) (div_pos one_pos hm).le mem_HALF hiM
  have hh0 : 0 ≤ 1 / 2 * (1 / m) := mul_nonneg (by norm_num) (div_pos one_pos hm).le
  have hn00 := n0f_nonneg s hs
  have hom : Mem (1 - n0f s) (idiv (iadd ONE (iinv (iadd (isq (iadd ONE (imul S S))) S))) (iadd (isq (iadd ONE (imul S S))) ONE)) := by
    have hlo1 : 0 < (iadd (isq (iadd ONE (imul S S))) S).1 := by
      have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + S.1; omega
    have hlo2 : 0 < (iadd (isq (iadd ONE (imul S S))) ONE).1 := by
      have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + D; omega
    have hi := mem_inv (by linarith [s1f_pos s]) hlo1 (mem_add hs1 hS)
    have hpi : 0 ≤ 1 + 1 / (s1f s + s) := by
      have := div_pos one_pos (show 0 < s1f s + s by linarith [s1f_pos s]); linarith
    have h := mem_div hpi (by linarith [s1f_pos s]) hlo2 (mem_one_add hi) (mem_add hs1 mem_ONE)
    rwa [omn0_eq s hs] at h
  have e1 : (n0parts S M iM).1 = imul (if Nat.blt 0 S.1 = true then
      iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) (iadd ONE (imul HALF iM)) := rfl
  have e2 : (n0parts S M iM).2.1 = isub (idiv (iadd ONE (iinv (iadd (isq (iadd ONE (imul S S))) S))) (iadd (isq (iadd ONE (imul S S))) ONE))
      (imul (if Nat.blt 0 S.1 = true then
        iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) (imul HALF iM)) := rfl
  have e3 : (n0parts S M iM).2.2 = isq (iadd ONE (imul S S)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; unfold g0f; exact mem_mul hn00 (by linarith) hn0 (mem_one_add hh)
  · rw [e2]
    have h := mem_sub hom (mem_mul hn00 hh0 hn0 hh)
    have e : 1 - n0f s - n0f s * (1 / 2 * (1 / m)) = 1 - g0f m s := by unfold g0f; ring
    rwa [e] at h
  · rw [e3]; exact hs1
set_option maxHeartbeats 2000000 in
lemma Y0_eq (m s : ℝ) (hs : 0 < s) (hm : 0 < m) :
    m / 2 * ((Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + (0 : ℝ) ^ 2)) *
      (1 + (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + (0 : ℝ) ^ 2)))) = m * (1 / 2) * g0f m s := by
  rw [Y_eq m s 0 hs hm]
  unfold Ytf nf isk2f g0f n0f skf
  have hm0 : m ≠ 0 := hm.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.sqrt_one, sub_zero, mul_one, div_one]
  first | (field_simp; ring) | field_simp | ring
noncomputable def cntF (m : ℕ) (x : ℝ) : ℕ := ((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card
def zD : Nat × Nat × Nat × Nat × Nat := (D, 0, 0, 0, 0)
def abelOK (m : ℕ) (f : ℝ → ℝ) : ℝ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ → Prop
  | _, [], _ => True
  | _, _ :: _, [] => False
  | Gh, c :: rest, u :: us =>
      c.1 ≤ c.2.1 ∧
      (∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ (u : ℝ) / D) ∧
      (cntF m c.2.1 : ℝ) ≤ Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 ∧
      (rest.headD zD).1 = c.2.1 ∧
      abelOK m f (Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) rest us
set_option maxHeartbeats 2000000 in
lemma cntF_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) : cntF m x ≤ cntF m y := by
  unfold cntF
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_lt_of_le hk.2 h⟩
set_option maxHeartbeats 2000000 in
lemma card_cell (m : ℕ) {x0 x1 : ℝ} (h : x0 ≤ x1) :
    (((Finset.Ico 1 m).filter (fun k : ℕ => x0 ≤ (k : ℝ) / m * D)).filter (fun k : ℕ => (k : ℝ) / m * D < x1)).card + cntF m x0 = cntF m x1 := by
  unfold cntF
  rw [Finset.filter_filter]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1))
    (fun k : ℕ => (k : ℝ) / m * D < x0)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have e1 : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1 ∧ (k : ℝ) / m * D < x0) =
      (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x0) := by
    apply Finset.filter_congr; intro k _; constructor
    · exact fun h' => h'.2
    · exact fun h' => ⟨lt_of_lt_of_le h' h, h'⟩
  have e2 : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1 ∧ ¬ (k : ℝ) / m * D < x0) =
      (Finset.Ico 1 m).filter (fun k : ℕ => x0 ≤ (k : ℝ) / m * D ∧ (k : ℝ) / m * D < x1) := by
    apply Finset.filter_congr; intro k _; constructor
    · exact fun h' => ⟨not_lt.mp h'.2, h'.1⟩
    · exact fun h' => ⟨h'.2, not_lt.mpr h'.1⟩
  rw [e1, e2] at h1
  omega
set_option maxHeartbeats 2000000 in
theorem abel_sound (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) : ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (us : List ℕ) (Gh : ℝ),
    abelOK m f Gh cs us →
    ∑ k ∈ (Finset.Ico 1 m).filter (fun k : ℕ => ((cs.headD zD).1 : ℝ) ≤ (k : ℝ) / m * D), f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev false cs us).2.1 / D + (abelRev false cs us).2.2.1 - (abelRev false cs us).2.2.2) / D +
      (Gh - cntF m ((cs.headD zD).1)) * (abelRev false cs us).1 / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cs
  induction cs with
  | nil =>
    intro us Gh _
    have hempty : (Finset.Ico 1 m).filter (fun k : ℕ => ((([] : List (ℕ × ℕ × ℕ × ℕ × ℕ)).headD zD).1 : ℝ) ≤ (k : ℝ) / m * D) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk' : (k : ℝ) < m := by exact_mod_cast hk.2
      have : (k : ℝ) / m * D < D := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmR]; nlinarith
      show ¬ ((D : ℕ) : ℝ) ≤ (k : ℝ) / m * D
      push_neg; exact this
    rw [hempty, Finset.sum_empty]
    have e : abelRev false [] us = (0, 0, 0, 0) := rfl
    rw [e]; simp
  | cons c rest ih =>
    intro us Gh hOK
    cases us with
    | nil => exact (hOK : False).elim
    | cons u us' =>
      obtain ⟨hle, hcell, hG, hhead, hrest⟩ := hOK
      set Gn : ℝ := Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 with hGn
      have IH := ih us' Gn hrest
      rw [hhead] at IH
      set r := abelRev false rest us' with hr
      have e : abelRev false (c :: rest) (u :: us') =
          (max u r.1, Nat.add r.2.1 (Nat.mul c.2.2.1 (max u r.1)), Nat.add r.2.2.1 (Nat.mul c.2.2.2.1 (max u r.1)),
            Nat.add r.2.2.2 (Nat.mul c.2.2.2.2 (max u r.1))) := rfl
      rw [e]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
      set M : ℕ := max u r.1 with hM
      show ∑ k ∈ (Finset.Ico 1 m).filter (fun k : ℕ => (c.1 : ℝ) ≤ (k : ℝ) / m * D), f ((k : ℝ) / m) ≤
        ((m : ℝ) * ((r.2.1 : ℝ) + (c.2.2.1 : ℝ) * (M : ℝ)) / D + ((r.2.2.1 : ℝ) + (c.2.2.2.1 : ℝ) * (M : ℝ)) -
          ((r.2.2.2 : ℝ) + (c.2.2.2.2 : ℝ) * (M : ℝ))) / D + (Gh - (cntF m (c.1 : ℝ) : ℝ)) * (M : ℝ) / D
      have hMu : (u : ℝ) ≤ M := by exact_mod_cast le_max_left u r.1
      have hMr : (r.1 : ℝ) ≤ M := by exact_mod_cast le_max_right u r.1
      have hx : (c.1 : ℝ) ≤ c.2.1 := by exact_mod_cast hle
      set T := (Finset.Ico 1 m).filter (fun k : ℕ => (c.1 : ℝ) ≤ (k : ℝ) / m * D) with hT
      have hsplit := Finset.sum_filter_add_sum_filter_not T (fun k : ℕ => (k : ℝ) / m * D < c.2.1) (fun k : ℕ => f ((k : ℝ) / m))
      have hrestset : T.filter (fun k : ℕ => ¬ (k : ℝ) / m * D < c.2.1) =
          (Finset.Ico 1 m).filter (fun k : ℕ => ((c.2.1 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) := by
        rw [hT, Finset.filter_filter]
        apply Finset.filter_congr; intro k _; constructor
        · exact fun h' => not_lt.mp h'.2
        · exact fun h' => ⟨le_trans hx h', not_lt.mpr h'⟩
      rw [hrestset] at hsplit
      have hcellsum : ∑ k ∈ T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1), f ((k : ℝ) / m) ≤
          ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) * ((M : ℝ) / D) := by
        have := Finset.sum_le_card_nsmul (T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)) (fun k : ℕ => f ((k : ℝ) / m)) ((M : ℝ) / D) (by
          intro k hk
          simp only [hT, Finset.mem_filter] at hk
          have h1 := hcell k hk.1.1 hk.1.2 hk.2.le
          calc f ((k : ℝ) / m) ≤ (u : ℝ) / D := h1
            _ ≤ (M : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hMu)
        simpa [nsmul_eq_mul] using this
      have hcard := card_cell m hx
      have hcardR : ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) = (cntF m c.2.1 : ℝ) - cntF m c.1 := by
        have : ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) + cntF m c.1 = cntF m c.2.1 := by exact_mod_cast hcard
        linarith
      rw [hcardR] at hcellsum
      have hGnF : 0 ≤ Gn - cntF m c.2.1 := by linarith
      have hIH2 : (Gn - cntF m c.2.1) * r.1 / D ≤ (Gn - cntF m c.2.1) * M / D := by
        rw [div_le_div_iff_of_pos_right hD]; exact mul_le_mul_of_nonneg_left hMr hGnF
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      rw [← hsplit]
      have key : ((cntF m c.2.1 : ℝ) - cntF m c.1) * ((M : ℝ) / D) + (Gn - cntF m c.2.1) * M / D =
          ((c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) * M / D + (Gh - cntF m c.1) * M / D := by
        rw [hGn]; ring
      have hfin : ((m : ℝ) * (r.2.1 + c.2.2.1 * M) / D + (r.2.2.1 + c.2.2.2.1 * M) - (r.2.2.2 + c.2.2.2.2 * M)) / D =
          ((m : ℝ) * r.2.1 / D + r.2.2.1 - r.2.2.2) / D + ((c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) * M / D := by
        ring
      linarith [hfin, key, hIH2, IH, hcellsum]
def gstep (m2 : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | c :: r, A, Bp, Bn =>
    let A' := Nat.add A c.2.2.1; let Bp' := Nat.add Bp c.2.2.2.1; let Bn' := Nat.add Bn c.2.2.2.2
    Nat.ble c.1 c.2.1 && Nat.beq (r.headD zD).1 c.2.1 &&
    ((Nat.ble c.2.1 A' && Nat.ble Bn' Bp') ||
      (Nat.ble Bn' Bp' && Nat.ble (Nat.mul m2 c.2.1) (Nat.mul (Nat.add (Nat.sub Bp' Bn') 1) D)) ||
      (Nat.beq c.2.1 D && Nat.ble D A' && Nat.ble Bn' (Nat.add Bp' 1))) &&
    gstep m2 r A' Bp' Bn'
def gridOK1 (m2 : Nat) (g : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  Nat.beq (g.headD zD).1 0 && gstep m2 g 0 0 0
set_option maxHeartbeats 2000000 in
lemma cntF_le_m (m : ℕ) (x : ℝ) : (cntF m x : ℝ) ≤ (m : ℝ) - 1 ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · right; exact h
  · left
    have : cntF m x ≤ m - 1 := by
      unfold cntF
      calc ((Finset.Ico 1 m).filter _).card ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
        _ = m - 1 := Nat.card_Ico 1 m
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
set_option maxHeartbeats 2000000 in
lemma cntF_le_real (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x) : (cntF m x : ℝ) ≤ x * m / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set y : ℝ := x * m / D with hy
  have hsub : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x) ⊆ Finset.Ico 1 (Nat.ceil y) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    have h1 : (k : ℝ) < y := by
      rw [hy]; have := hk.2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hmR] at this
      rw [lt_div_iff₀ hD]; linarith
    exact Nat.lt_ceil.mpr h1
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  unfold cntF
  have h2 : ((Nat.ceil y - 1 : ℕ) : ℝ) ≤ y := by
    rcases Nat.eq_zero_or_pos (Nat.ceil y) with h0 | hpos
    · rw [h0]; simp; positivity
    · rw [Nat.cast_sub (by omega)]
      have := Nat.ceil_lt_add_one (show 0 ≤ y by positivity)
      push_cast; linarith
  calc (((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card : ℝ) ≤ ((Nat.ceil y - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ y := h2
set_option maxHeartbeats 2000000 in
lemma cntF_le_nat (m m2 n : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (x : ℝ) (hx : (m2 : ℝ) * x ≤ ((n : ℝ) + 1) * D) :
    (cntF m x : ℝ) ≤ n := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have hsub : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x) ⊆ Finset.Ico 1 (n + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    have h1 : (k : ℝ) * D < x * m := by
      have := hk.2; rw [div_mul_eq_mul_div, div_lt_iff₀ hmR] at this; linarith
    have hx0 : 0 ≤ x := by
      by_contra hc; push_neg at hc
      have : (k : ℝ) * D ≥ 0 := by positivity
      nlinarith
    have h2 : x * m ≤ x * m2 := mul_le_mul_of_nonneg_left hmm' hx0
    have h3 : (k : ℝ) * D < ((n : ℝ) + 1) * D := by nlinarith
    have h4 : (k : ℝ) < (n : ℝ) + 1 := by
      by_contra hc; push_neg at hc; nlinarith
    exact_mod_cast h4
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  unfold cntF
  have : ((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card ≤ n := by omega
  exact_mod_cast this
set_option maxHeartbeats 2000000 in
theorem gstep_sound (m m2 : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (A Bp Bn : ℕ), gstep m2 cs A Bp Bn = true →
      (∀ c ∈ cs, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) →
      abelOK m f ((A : ℝ) * m / D + Bp - Bn) cs (cs.map F) := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cs
  induction cs with
  | nil => intro A Bp Bn _ _; trivial
  | cons c rest ih =>
    intro A Bp Bn hg hcell
    show abelOK m f ((A : ℝ) * m / D + Bp - Bn) (c :: rest) (F c :: rest.map F)
    · have e : gstep m2 (c :: rest) A Bp Bn =
          (Nat.ble c.1 c.2.1 && Nat.beq (rest.headD zD).1 c.2.1 &&
          ((Nat.ble c.2.1 (Nat.add A c.2.2.1) && Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add Bp c.2.2.2.1)) ||
            (Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add Bp c.2.2.2.1) &&
              Nat.ble (Nat.mul m2 c.2.1) (Nat.mul (Nat.add (Nat.sub (Nat.add Bp c.2.2.2.1) (Nat.add Bn c.2.2.2.2)) 1) D)) ||
            (Nat.beq c.2.1 D && Nat.ble D (Nat.add A c.2.2.1) && Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add (Nat.add Bp c.2.2.2.1) 1))) &&
          gstep m2 rest (Nat.add A c.2.2.1) (Nat.add Bp c.2.2.2.1) (Nat.add Bn c.2.2.2.2)) := rfl
      rw [e] at hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hg
      obtain ⟨⟨⟨hle, hhead⟩, hcases⟩, hgr⟩ := hg
      have hGn : ((A : ℝ) * m / D + Bp - Bn) + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 =
          (((A + c.2.2.1 : ℕ) : ℝ) * m / D + ((Bp + c.2.2.2.1 : ℕ) : ℝ) - ((Bn + c.2.2.2.2 : ℕ) : ℝ)) := by
        push_cast; ring
      refine ⟨hle, ?_, ?_, hhead, ?_⟩
      · intro k hk h1 h2
        exact hcell c (List.mem_cons.mpr (Or.inl rfl)) k hk h1 h2
      · rw [hGn]
        set A' := A + c.2.2.1
        set Bp' := Bp + c.2.2.2.1
        set Bn' := Bn + c.2.2.2.2
        rcases hcases with (⟨ha, hb⟩ | ⟨hb, hc⟩) | ⟨⟨hd, he⟩, hf⟩
        · -- (a)
          have h1 := cntF_le_real m hm (c.2.1 : ℝ) (Nat.cast_nonneg _)
          have h2 : (c.2.1 : ℝ) * m / D ≤ (A' : ℝ) * m / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hmR.le
          have h3 : (Bn' : ℝ) ≤ Bp' := by exact_mod_cast hb
          linarith
        · -- (b)
          have hx : (m2 : ℝ) * (c.2.1 : ℝ) ≤ (((Bp' - Bn' : ℕ) : ℝ) + 1) * D := by
            have : ((m2 * c.2.1 : ℕ) : ℝ) ≤ (((Bp' - Bn' + 1) * D : ℕ) : ℝ) := by exact_mod_cast hc
            push_cast at this; linarith
          have h1 := cntF_le_nat m m2 (Bp' - Bn') hm hmm (c.2.1 : ℝ) hx
          have h2 : ((Bp' - Bn' : ℕ) : ℝ) = (Bp' : ℝ) - Bn' := by rw [Nat.cast_sub hb]
          have h3 : (0 : ℝ) ≤ (A' : ℝ) * m / D := by positivity
          linarith
        · -- (c)
          have hD' : (c.2.1 : ℝ) = D := by exact_mod_cast hd
          have hcnt : (cntF m c.2.1 : ℝ) ≤ (m : ℝ) - 1 := by
            rcases cntF_le_m m c.2.1 with h | h
            · exact h
            · omega
          have h2 : (m : ℝ) ≤ (A' : ℝ) * m / D := by
            rw [le_div_iff₀ hD]
            have : (D : ℝ) ≤ A' := by exact_mod_cast he
            nlinarith
          have h3 : (Bn' : ℝ) ≤ Bp' + 1 := by exact_mod_cast hf
          linarith
      · rw [hGn]
        apply ih (A + c.2.2.1) (Bp + c.2.2.2.1) (Bn + c.2.2.2.2) hgr
        intro c' hc' k hk h1 h2
        exact hcell c' (List.mem_cons.mpr (Or.inr hc')) k hk h1 h2
noncomputable def jsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * (2 * (Ytf m s κ * ef m s κ) + ef m s κ * ef m s κ)
noncomputable def Jf (m : ℕ) (s : ℝ) : ℝ :=
  ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - ((m : ℝ) * (1 / 2) * g0f m s) ^ 2) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Ytf m s ((k : ℝ) / m) * ef m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ^ 2)
set_option maxHeartbeats 2000000 in
lemma mem_C2 : Mem 2 C2 := by have := mem_cq 2 1 (by norm_num); unfold C2; simpa using this
set_option maxHeartbeats 2000000 in
lemma Ytf_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : 0 ≤ Ytf m s κ := by
  unfold Ytf isk2f
  exact mul_nonneg (nf_nonneg s κ hs hκ) (add_nonneg (mul_nonneg hm.le (by norm_num)) (mul_nonneg (by positivity) (by norm_num)))
set_option maxHeartbeats 2000000 in
lemma ef_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) : 0 ≤ ef m s κ := by
  unfold ef iRf
  exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hs (skf_pos s κ).le) (div_pos one_pos hm).le)
set_option maxHeartbeats 2000000 in
lemma cellU_eq1 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).1 =
      (imul (iadd (isub ONE (ka, kb)) iM)
        (iadd (imul C2 (imul (prof2 S (ka, kb) M iM H).2.2.2.1 (prof2 S (ka, kb) M iM H).2.2.2.2.1))
          (imul (prof2 S (ka, kb) M iM H).2.2.2.2.1 (prof2 S (ka, kb) M iM H).2.2.2.2.1))).2 := rfl
set_option maxHeartbeats 2000000 in
lemma cellU_jf {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H) :
    jsum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).1 := by
  rw [cellU_eq1]
  obtain ⟨_, _, _, hY, he⟩ := prof2_mem hs hκ0 hκ1 hm hS hK hM hiM hH
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hY0 := Ytf_nonneg m s κ hm hs hκ2
  have he0 := ef_nonneg m s κ hm hs
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have hYe := mem_mul hY0 he0 hY he
  have h2 := mem_mul (by norm_num) (mul_nonneg hY0 he0) mem_C2 hYe
  have hee := mem_mul he0 he0 he he
  have hsum := mem_add h2 hee
  have h := mem_mul hW0 (by positivity) hW hsum
  exact h.2
set_option maxHeartbeats 2000000 in
lemma le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  have := le_ceil_div a b hb
  unfold cdiv; simp only [Nat.add_eq, Nat.sub_eq]; exact this
set_option maxHeartbeats 2000000 in
lemma corrUp_ge (P Qp Qn mlo m2 m : ℕ) (h1 : 1 ≤ mlo) (hlo : mlo ≤ m) (hhi : m ≤ m2) :
    2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) ≤ (corrUp (P, Qp, Qn) mlo m2 : ℝ) := by
  have hmlo : (0 : ℝ) < mlo := by exact_mod_cast h1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 hlo)
  have hm2 : (0 : ℝ) < m2 := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le h1 hlo) hhi)
  have hlo' : (mlo : ℝ) ≤ m := by exact_mod_cast hlo
  have hhi' : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPm : 2 * (P : ℝ) / m ≤ 2 * P / mlo := div_le_div_of_nonneg_left (by positivity) hmlo hlo'
  have hc1 := le_cdiv (2 * P) mlo (by omega)
  unfold corrUp
  split
  · rename_i h
    have hq : Qn ≤ Qp := Nat.le_of_ble_eq_true h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add]
    have hc2 := le_cdiv (2 * (Qp - Qn)) (mlo * mlo) (by positivity)
    have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
    have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
    have hQm : 2 * ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ 2 * ((Qp - Qn : ℕ) : ℝ) / ((mlo * mlo : ℕ) : ℝ) := by
      rw [hQ]; push_cast
      apply div_le_div_of_nonneg_left (by linarith [hQ0]) (mul_pos hmlo hmlo)
      nlinarith
    push_cast at hc1 hc2 ⊢
    have e : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) = 2 * P / m + 2 * ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 := by ring
    rw [e]
    push_cast at hQm
    linarith
  · rename_i h
    have hq : Qp < Qn := by
      have : ¬ Qn ≤ Qp := fun h' => h (by rw [Nat.ble_eq]; exact h')
      omega
    simp only [Nat.mul_eq, Nat.sub_eq]
    show 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) ≤ ((cdiv (2 * P) mlo - (2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ)
    have hfl : (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) ≤ ((2 * (Qn - Qp) : ℕ) : ℝ) / ((m2 * m2 : ℕ) : ℝ) := Nat.cast_div_le
    have hQ : ((Qn - Qp : ℕ) : ℝ) = (Qn : ℝ) - Qp := by rw [Nat.cast_sub hq.le]
    have hQm : 2 * ((Qn : ℝ) - Qp) / ((m2 : ℝ) * m2) ≤ 2 * ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by linarith [(show (Qp : ℝ) < Qn by exact_mod_cast hq)]) (pow_pos hm 2)
      nlinarith
    have hsub : (cdiv (2 * P) mlo : ℝ) - (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) ≤
        ((cdiv (2 * P) mlo - (2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) := by
      rcases le_total ((2 * (Qn - Qp)) / (m2 * m2)) (cdiv (2 * P) mlo) with h' | h'
      · rw [Nat.cast_sub h']
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        have : (cdiv (2 * P) mlo : ℝ) ≤ (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) := by exact_mod_cast h'
        linarith
    push_cast at hfl hc1
    have e : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) = 2 * P / m - 2 * ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by ring
    rw [e]
    rw [hQ] at hfl
    linarith
set_option maxHeartbeats 2000000 in
lemma abel_fst_ge (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) :
    ((abelRev false cells U).2.1 : ℝ) / D ≤ ((abel false cells U).1 : ℝ) := by
  have h := le_ceil_divD (abelRev false cells U).2.1
  have e : (abel false cells U).1 = Nat.div (Nat.add 18446744073709551615 (abelRev false cells U).2.1) D := rfl
  rw [e]
  simp only [Nat.add_eq]
  exact h
set_option maxHeartbeats 2000000 in
lemma abel_snd (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel false cells U).2.1 = (abelRev false cells U).2.2.1 := rfl
set_option maxHeartbeats 2000000 in
lemma abel_thd (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel false cells U).2.2 = (abelRev false cells U).2.2.2 := rfl
set_option maxHeartbeats 2000000 in
lemma Jf_div (m : ℕ) (hm : 0 < m) (s : ℝ) :
    Jf m s / (m : ℝ) ^ 3 = (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) -
      2 * (∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Ytf m s ((k : ℝ) / m) * ef m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ^ 2) =
      (m : ℝ) * ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold jsum
    first | (field_simp; ring) | field_simp | ring
  unfold Jf
  rw [hsum]
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
theorem blockJ_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    (hJ : 0 < (blockVal false cells S1 S2 mc m2).1) :
    ((blockVal false cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1
        (iadd ONE (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1))) QUARTER
  have e : (blockVal false cells S1 S2 mc m2).1 = Nat.sub mainI.1 (corrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Jf_div m hm s]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      jsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_jf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (jsum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (jsum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr : 2 * (((abel false cells (cells.map Fc)).1 : ℝ) / m + (((abel false cells (cells.map Fc)).2.1 : ℝ) -
      (abel false cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel false cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * (max (1 - g0f m s) 0 * (1 + g0f m s)) * (1 / 4)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h2 := mem_add mem_ONE hg0
    have h3 := mem_mul (le_max_right _ _) (by linarith) hom h2
    have h4 := mem_mul (by linarith) (mul_nonneg (le_max_right _ _) (by linarith)) h1 h3
    have h5 := mem_mul (mul_nonneg (by linarith) (mul_nonneg (le_max_right _ _) (by linarith))) (by norm_num) h4 mem_QUARTER
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
set_option maxHeartbeats 2000000 in
lemma mem_C016 : Mem (4 / 25) C016 := by have := mem_cq 4 25 (by norm_num); unfold C016; simpa using this
noncomputable def eoBf (m s κ : ℝ) : ℝ := ef m s κ / (m * (1 / 2) * g0f m s)
noncomputable def dsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * ((2 / 25 * iRf s κ) * (1 + eoBf m s κ))
noncomputable def Dbf (m : ℕ) (s : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((m : ℝ) / 2 - (m : ℝ) * (1 / 2) * g0f m s) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m))
set_option maxHeartbeats 2000000 in
lemma imul_lo_ge (a b : I) (ha : D ≤ a.1) (hb : D ≤ b.1) : D ≤ (imul a b).1 := by
  show D ≤ Nat.div (Nat.mul a.1 b.1) D
  rw [Nat.mul_eq]
  show D ≤ a.1 * b.1 / D
  exact (Nat.le_div_iff_mul_le D_posN).2 (Nat.mul_le_mul ha hb)
set_option maxHeartbeats 2000000 in
lemma g0f_pos (m s : ℝ) (hm : 0 < m) (hs : 0 < s) : 0 < g0f m s := by
  unfold g0f n0f
  have := s1f_pos s
  exact mul_pos (div_pos hs (by linarith)) (by positivity)
set_option maxHeartbeats 2000000 in
lemma eoBf_eqA (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) :
    eoBf m s κ = 4 / 25 * (iRf s κ * (1 / m) ^ 2) / g0f m s := by
  unfold eoBf ef
  have hg := g0f_pos m s hm hs
  have hm0 : m ≠ 0 := hm.ne'
  have hg0 : g0f m s ≠ 0 := hg.ne'
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
lemma eoBf_eqS (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) :
    eoBf m s κ = 4 / 25 * (s1f s + 1) / (m * m * (skf s κ * (1 + 1 / 2 * (1 / m)))) := by
  unfold eoBf ef iRf g0f n0f
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hm0 : m ≠ 0 := hm.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hp : s1f s + 1 ≠ 0 := by linarith
  have hk : skf s κ ≠ 0 := h2.ne'
  have hq : 1 + 1 / 2 * (1 / m) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
lemma eoBf_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) : 0 ≤ eoBf m s κ := by
  rw [eoBf_eqA m s κ hm hs]
  have := g0f_pos m s hm hs
  have : 0 ≤ iRf s κ := div_nonneg hs.le (skf_pos s κ).le
  positivity
set_option maxHeartbeats 2000000 in
lemma cellU_eq2 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.1 =
      (imul (iadd (isub ONE (ka, kb)) iM)
        (imul (imul C008 (prof2 S (ka, kb) M iM H).2.1)
          (iadd ONE (if Nat.blt 0 g0.1 then idiv (imul C016 (imul (prof2 S (ka, kb) M iM H).2.1 iM2)) g0
            else idiv (imul C016 (iadd s1 ONE))
              (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM)))))))).2 := rfl
set_option maxHeartbeats 2000000 in
lemma cellU_df {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 < s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hM1 : D ≤ M.1) (hiM : Mem (1 / m) iM) (hH : HOK s H)
    (hg0 : Mem (g0f m s) g0) (hs1 : Mem (s1f s) s1) (hiM2 : Mem ((1 / m) ^ 2) iM2) :
    dsum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.1 := by
  have hD := D_pos
  rw [cellU_eq2]
  obtain ⟨_, hiR, _, _, _⟩ := prof2_mem hs.le hκ0 hκ1 hm hS hK hM hiM hH
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs.le (skf_pos s κ).le
  have hm1 : 0 ≤ 1 / m := (div_pos one_pos hm).le
  have hE : Mem (eoBf m s κ) (if Nat.blt 0 g0.1 then idiv (imul C016 (imul (prof2 S (ka, kb) M iM H).2.1 iM2)) g0
      else idiv (imul C016 (iadd s1 ONE))
        (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM))))) := by
    split
    · rename_i h
      have hg1 : 0 < g0.1 := lt_of_blt h
      have hgp : 0 < g0f m s := g0f_pos m s hm hs
      rw [eoBf_eqA m s κ hm hs]
      have hnum := mem_mul (by norm_num) (mul_nonneg hiR0 (by positivity)) mem_C016 (mem_mul hiR0 (by positivity) hiR hiM2)
      exact mem_div (by positivity) hgp hg1 hnum hg0
    · rw [eoBf_eqS m s κ hm hs]
      have hk2 : Mem (κ ^ 2) (imul (ka, kb) (ka, kb)) := mem_sq hκ0 hK
      have hsk : Mem (skf s κ) (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) := by
        unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
      have hh : Mem (1 + 1 / 2 * (1 / m)) (iadd ONE (imul HALF iM)) :=
        mem_one_add (mem_mul (by norm_num) hm1 mem_HALF hiM)
      have hden := mem_mul (mul_nonneg hm.le hm.le) (mul_nonneg (skf_pos s κ).le (by positivity)) (mem_mul hm.le hm.le hM hM)
        (mem_mul (skf_pos s κ).le (by positivity) hsk hh)
      have hnum := mem_mul (by norm_num) (by linarith [s1f_pos s]) mem_C016 (mem_add hs1 mem_ONE)
      have hlo : 0 < (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM)))).1 := by
        have h1 : D ≤ (imul M M).1 := imul_lo_ge M M hM1 hM1
        have h2 : D ≤ (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM))).1 :=
          imul_lo_ge _ _ (D_le_isq_one_add _) (Nat.le_add_right D _)
        exact lt_of_lt_of_le D_posN (imul_lo_ge _ _ h1 h2)
      exact mem_div (by linarith [s1f_pos s]) (by have := skf_pos s κ; positivity) hlo hnum hden
  have hE0 := eoBf_nonneg m s κ hm hs
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by linarith
  have h08 := mem_mul (by norm_num) hiR0 mem_C008 hiR
  have h1E := mem_one_add hE
  have hprod := mem_mul (mul_nonneg (by norm_num) hiR0) (by linarith) h08 h1E
  have h := mem_mul hW0 (mul_nonneg (mul_nonneg (by norm_num) hiR0) (by linarith)) hW hprod
  exact h.2
noncomputable def ysum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * ((m * (1 / 2) * g0f m s + ef m s κ) * ef m s κ)
noncomputable def J2f (m : ℕ) (s : ℝ) : ℝ :=
  (((m : ℝ) + 1) * ((m : ℝ) * (1 / 2) * g0f m s) ^ 2 / 4 +
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (((m : ℝ) * (1 / 2) * g0f m s + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / (m : ℝ) ^ 3
set_option maxHeartbeats 2000000 in
lemma mem_C116 : Mem (1 / 16) C116 := by have := mem_cq 1 16 (by norm_num); unfold C116; simpa using this
set_option maxHeartbeats 2000000 in
lemma cellU_eq3 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.2 =
      (imul (iadd (isub ONE (ka, kb)) iM) (imul (iadd Y0 (prof2 S (ka, kb) M iM H).2.2.2.2.1) (prof2 S (ka, kb) M iM H).2.2.2.2.1)).2 := rfl
set_option maxHeartbeats 2000000 in
lemma cellU_yf {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H)
    (hY0 : Mem (m * (1 / 2) * g0f m s) Y0) (hg00 : 0 ≤ g0f m s) :
    ysum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.2 := by
  rw [cellU_eq3]
  obtain ⟨_, _, _, _, he⟩ := prof2_mem hs hκ0 hκ1 hm hS hK hM hiM hH
  have he0 := ef_nonneg m s κ hm hs
  have hY00 : 0 ≤ m * (1 / 2) * g0f m s := by positivity
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have hsum := mem_add hY0 he
  have hp := mem_mul (by linarith) he0 hsum he
  have h := mem_mul hW0 (mul_nonneg (by linarith) he0) hW hp
  exact h.2
set_option maxHeartbeats 2000000 in
lemma halfCorrUp_ge (P Qp Qn mlo m2 m : ℕ) (h1 : 1 ≤ mlo) (hlo : mlo ≤ m) (hhi : m ≤ m2) :
    (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ (halfCorrUp (P, Qp, Qn) mlo m2 : ℝ) := by
  have hmlo : (0 : ℝ) < mlo := by exact_mod_cast h1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 hlo)
  have hlo' : (mlo : ℝ) ≤ m := by exact_mod_cast hlo
  have hhi' : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPm : (P : ℝ) / m ≤ P / mlo := div_le_div_of_nonneg_left hP0 hmlo hlo'
  have hc1 := le_cdiv P mlo (by omega)
  unfold halfCorrUp
  split
  · rename_i h
    have hq : Qn ≤ Qp := Nat.le_of_ble_eq_true h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add]
    have hc2 := le_cdiv (Qp - Qn) (mlo * mlo) (by positivity)
    have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
    have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
    have hQm : ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ ((Qp - Qn : ℕ) : ℝ) / ((mlo * mlo : ℕ) : ℝ) := by
      rw [hQ]; push_cast
      apply div_le_div_of_nonneg_left hQ0 (mul_pos hmlo hmlo)
      nlinarith
    push_cast at hc1 hc2 hQm ⊢
    linarith
  · rename_i h
    have hq : Qp < Qn := by
      have : ¬ Qn ≤ Qp := fun h' => h (by rw [Nat.ble_eq]; exact h')
      omega
    simp only [Nat.mul_eq, Nat.sub_eq]
    show (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ ((cdiv P mlo - (Qn - Qp) / (m2 * m2) : ℕ) : ℝ)
    have hfl : (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) ≤ ((Qn - Qp : ℕ) : ℝ) / ((m2 * m2 : ℕ) : ℝ) := Nat.cast_div_le
    have hQ : ((Qn - Qp : ℕ) : ℝ) = (Qn : ℝ) - Qp := by rw [Nat.cast_sub hq.le]
    have hQm : ((Qn : ℝ) - Qp) / ((m2 : ℝ) * m2) ≤ ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by linarith [(show (Qp : ℝ) < Qn by exact_mod_cast hq)]) (pow_pos hm 2)
      nlinarith
    have hsub : (cdiv P mlo : ℝ) - (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) ≤ ((cdiv P mlo - (Qn - Qp) / (m2 * m2) : ℕ) : ℝ) := by
      rcases le_total ((Qn - Qp) / (m2 * m2)) (cdiv P mlo) with h' | h'
      · rw [Nat.cast_sub h']
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        have : (cdiv P mlo : ℝ) ≤ (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) := by exact_mod_cast h'
        linarith
    push_cast at hfl hc1
    rw [hQ] at hfl
    have e : (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 = P / m - ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by ring
    rw [e]
    linarith
set_option maxHeartbeats 2000000 in
theorem blockB_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) :
    ((blockVal false cells S1 S2 mc m2).2.2.1 : ℝ) ≤ ((m : ℝ) * (1 / 2) * g0f m s) * D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, _, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hY := mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have e : (blockVal false cells S1 S2 mc m2).2.2.1 =
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1).1 := rfl
  rw [e]
  exact hY.1
noncomputable def fJ (x : ℝ) : ℝ := (x - 1 + Real.exp (-x)) / x ^ 2
set_option maxHeartbeats 2000000 in
lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
set_option maxHeartbeats 2000000 in
lemma gJ_nonpos (x : ℝ) (hx : 0 ≤ x) : 2 - x - (x + 2) * Real.exp (-x) ≤ 0 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ => (2 - x) * Real.exp x - x - 2) ((-1) * Real.exp y + (2 - y) * Real.exp y - 1) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => 2 - x) (-1) y := (hasDerivAt_id' y).const_sub 2
    exact ((h1.mul (Real.hasDerivAt_exp y)).sub (hasDerivAt_id' y)).sub_const 2
  have hmono : AntitoneOn (fun x : ℝ => (2 - x) * Real.exp x - x - 2) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      have he : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
      have hpos := Real.exp_pos y
      have h2 : (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_right he hpos.le
      rw [mul_comm (Real.exp (-y)), exp_mul_exp_neg] at h2
      linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [sub_zero, Real.exp_zero, mul_one] at h0
  have hE := Real.exp_pos (-x)
  have h3 : ((2 - x) * Real.exp x - x - 2) * Real.exp (-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hE.le
  have e1 : ((2 - x) * Real.exp x - x - 2) * Real.exp (-x) = (2 - x) * (Real.exp x * Real.exp (-x)) - (x + 2) * Real.exp (-x) := by ring
  rw [e1, exp_mul_exp_neg] at h3
  linarith
set_option maxHeartbeats 2000000 in
lemma hasDerivAt_fJ (x : ℝ) (hx0 : x ≠ 0) :
    HasDerivAt fJ (((1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x)) / (x ^ 2) ^ 2) x := by
  have hN : HasDerivAt (fun x : ℝ => x - 1 + Real.exp (-x)) (1 + Real.exp (-x) * (-1)) x :=
    ((hasDerivAt_id' x).sub_const 1).add ((hasDerivAt_neg x).exp)
  have hN' : HasDerivAt (fun x : ℝ => x - 1 + Real.exp (-x)) (1 - Real.exp (-x)) x := hN.congr_deriv (by ring)
  have hD : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  exact hN'.div hD (pow_ne_zero 2 hx0)
set_option maxHeartbeats 2000000 in
lemma fJ_antitone : AntitoneOn fJ (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_fJ x (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_fJ x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_fJ x (ne_of_gt hx)).deriv]
    have hg := gJ_nonpos x (le_of_lt hx)
    rw [div_nonpos_iff]; right
    refine ⟨?_, by positivity⟩
    have e : (1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x) = x * (2 - x - (x + 2) * Real.exp (-x)) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hg
set_option maxHeartbeats 2000000 in
lemma fJ_ge1 (x : ℝ) (hx : 0 < x) : (x - 1) / x ^ 2 ≤ fJ x := by
  unfold fJ
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Real.exp_pos (-x)]
set_option maxHeartbeats 2000000 in
lemma Tn4_eq (x : ℝ) : Tn 4 x = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
  first
    | (simp only [Tn, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring)
    | (simp [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
    | (norm_num [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
set_option maxHeartbeats 2000000 in
lemma Tn3_eq (x : ℝ) : Tn 3 x = 1 - x + x ^ 2 / 2 := by
  first
    | (simp only [Tn, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring)
    | (simp [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
    | (norm_num [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
set_option maxHeartbeats 2000000 in
lemma exp_neg_ge3 (x : ℝ) (hx : 0 ≤ x) : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := alt_exp 4 x hx
  rw [Tn4_eq, show ((-1 : ℝ)) ^ 4 = 1 by norm_num, one_mul] at h
  linarith
set_option maxHeartbeats 2000000 in
lemma exp_neg_le2 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := alt_exp 3 x hx
  rw [Tn3_eq, show ((-1 : ℝ)) ^ 3 = -1 by norm_num] at h
  linarith
set_option maxHeartbeats 2000000 in
lemma fJ_ge2 (x : ℝ) (hx : 0 < x) : 1 / 2 - x / 6 ≤ fJ x := by
  have h := exp_neg_ge3 x hx.le
  unfold fJ
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hx 3]
set_option maxHeartbeats 2000000 in
lemma chi_le (τ y : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) : (τ * y - 1 + Real.exp (-(τ * y))) / 2 ≤ τ ^ 2 * y ^ 2 / 4 := by
  have h := exp_neg_le2 (τ * y) (mul_nonneg hτ hy)
  nlinarith
set_option maxHeartbeats 2000000 in
lemma chid_le (τ y : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) : (τ - τ * Real.exp (-(τ * y))) / 2 ≤ τ ^ 2 * y / 2 := by
  have h : 1 - τ * y ≤ Real.exp (-(τ * y)) := by have := Real.add_one_le_exp (-(τ * y)); linarith
  have : τ * (1 - τ * y) ≤ τ * Real.exp (-(τ * y)) := mul_le_mul_of_nonneg_left h hτ
  nlinarith
set_option maxHeartbeats 2000000 in
lemma chi_half (τ m : ℝ) (h : 0 < τ * m) :
    (τ * (m / 2) - 1 + Real.exp (-(τ * (m / 2)))) / 2 = τ ^ 2 * m ^ 2 / 8 * fJ (τ * m / 2) := by
  unfold fJ
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul h.ne'
  have hm0 : m ≠ 0 := right_ne_zero_of_mul h.ne'
  have e : τ * (m / 2) = τ * m / 2 := by ring
  rw [e]
  field_simp
  ring
set_option maxHeartbeats 2000000 in
lemma omexp_div_antitone (B : ℝ) (hB : 0 ≤ B) : AntitoneOn (fun τ : ℝ => (1 - Real.exp (-(τ * B))) / τ) (Set.Ioi 0) := by
  have hq : ∀ τ : ℝ, τ ≠ 0 → HasDerivAt (fun t : ℝ => (1 - Real.exp (-(t * B))) / t)
      ((-(Real.exp (-(τ * B)) * -(1 * B)) * τ - (1 - Real.exp (-(τ * B))) * 1) / τ ^ 2) τ := by
    intro τ hτ0
    have h1 : HasDerivAt (fun t : ℝ => -(t * B)) (-(1 * B)) τ := ((hasDerivAt_id' τ).mul_const B).neg
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t * B))) (-(Real.exp (-(τ * B)) * -(1 * B))) τ := h1.exp.const_sub 1
    exact h3.div (hasDerivAt_id' τ) hτ0
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hq x (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hq x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hq x (ne_of_gt hx)).deriv]
    rw [div_nonpos_iff]; right
    refine ⟨?_, by positivity⟩
    have hxB : 0 ≤ x * B := mul_nonneg (le_of_lt hx) hB
    have he : 1 + x * B ≤ Real.exp (x * B) := by have := Real.add_one_le_exp (x * B); linarith
    have hE := Real.exp_pos (-(x * B))
    have h2 : (1 + x * B) * Real.exp (-(x * B)) ≤ Real.exp (x * B) * Real.exp (-(x * B)) := mul_le_mul_of_nonneg_right he hE.le
    rw [exp_mul_exp_neg] at h2
    nlinarith
noncomputable def Ah (u : ℝ) : ℝ := 1 / Real.sinh (u / 2)
noncomputable def Rh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := Real.sqrt (Ah u ^ 2 + ((k : ℝ) / m) ^ 2)
noncomputable def Yh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := (m : ℝ) / 2 *
  ((Real.sqrt (1 + Ah u ^ 2) - Rh m k u) * (1 + Ah u ^ 2 / (2 * (m : ℝ) * (Ah u ^ 2 + ((k : ℝ) / m) ^ 2))))
noncomputable def eh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := 2 / 25 / ((m : ℝ) * Rh m k u)
noncomputable def Jh (m : ℕ) (u : ℝ) : ℝ := ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yh m 0 u ^ 2) -
  2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yh m k u * eh m k u + eh m k u ^ 2)
set_option maxHeartbeats 2000000 in
lemma sinh_half_pos (u : ℝ) (hu : 0 < u) : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)
set_option maxHeartbeats 2000000 in
lemma Yh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Yh m k u = Ytf m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Y_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs hmR]
  rfl
set_option maxHeartbeats 2000000 in
lemma Yh0_eq (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Yh m 0 u = (m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Y0_eq (m : ℝ) (Real.sinh (u / 2)) hs hmR]
  unfold Yh Rh Ah
  simp only [Nat.cast_zero, zero_div]
set_option maxHeartbeats 2000000 in
lemma eh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : eh m k u = ef m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← e_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs hmR]
  rfl
set_option maxHeartbeats 2000000 in
lemma Jh_eq (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Jh m u = Jf m (Real.sinh (u / 2)) := by
  unfold Jh Jf
  rw [Yh0_eq m hm u hu]
  have hs : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yh m k u * eh m k u + eh m k u ^ 2) =
      ((m : ℝ) + 1 - k) * (2 * Ytf m (Real.sinh (u / 2)) ((k : ℝ) / m) * ef m (Real.sinh (u / 2)) ((k : ℝ) / m) +
        ef m (Real.sinh (u / 2)) ((k : ℝ) / m) ^ 2) := by
    intro k _; rw [Yh_eq m k hm u hu, eh_eq m k hm u hu]
  rw [Finset.sum_congr rfl hs]
def exAll (m : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, c :: r => Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
      Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) r
def gridEx (m : Nat) (cells : List (Nat × Nat × Nat × Nat × Nat)) : Bool := Nat.beq cells.length (Nat.sub m 1) && exAll m 0 cells
set_option maxHeartbeats 2000000 in
theorem abel_exact_sound (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (j : ℕ), exAll m j cells = true → j + cells.length + 1 ≤ m →
      (∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) →
      ∑ k ∈ Finset.Ico (j + 1) (j + 1 + cells.length), f ((k : ℝ) / m) ≤ ((abelRev true cells (cells.map F)).2.2.1 : ℝ) / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cells
  induction cells with
  | nil => intro j _ _ _; simp [abelRev]
  | cons c rest ih =>
    intro j hex hlen hcell
    have e : exAll m j (c :: rest) = (Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
        Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) rest) := rfl
    rw [e] at hex
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hex
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, hp⟩, _⟩, hr⟩ := hex
    have ea : abelRev true (c :: rest) (F c :: rest.map F) =
        (F c, Nat.add (abelRev true rest (rest.map F)).2.1 (Nat.mul c.2.2.1 (F c)),
          Nat.add (abelRev true rest (rest.map F)).2.2.1 (Nat.mul c.2.2.2.1 (F c)),
          Nat.add (abelRev true rest (rest.map F)).2.2.2 (Nat.mul c.2.2.2.2 (F c))) := rfl
    rw [List.map_cons, ea]
    simp only [Nat.add_eq, Nat.mul_eq, hp, one_mul, Nat.cast_add]
    have hlen' : (j + 1) + rest.length + 1 ≤ m := by simp only [List.length_cons] at hlen; omega
    have IH := ih (j + 1) hr hlen' (fun c' hc' => hcell c' (List.mem_cons.mpr (Or.inr hc')))
    have hsplit : ∑ k ∈ Finset.Ico (j + 1) (j + 1 + (c :: rest).length), f ((k : ℝ) / m) =
        f (((j + 1 : ℕ) : ℝ) / m) + ∑ k ∈ Finset.Ico (j + 1 + 1) (j + 1 + 1 + rest.length), f ((k : ℝ) / m) := by
      rw [List.length_cons, show j + 1 + (rest.length + 1) = j + 1 + 1 + rest.length by omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hsplit]
    have hk : j + 1 ∈ Finset.Ico 1 m := by simp only [List.length_cons] at hlen; rw [Finset.mem_Ico]; omega
    have hc1 : (c.1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / m * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
      have : ((c.1 * m : ℕ) : ℝ) ≤ (((j + 1) * D : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢; linarith
    have hc2 : ((j + 1 : ℕ) : ℝ) / m * D ≤ c.2.1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
      have : ((((j + 1) * D : ℕ)) : ℝ) ≤ ((c.2.1 * m : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    have hf := hcell c (List.mem_cons.mpr (Or.inl rfl)) (j + 1) hk hc1 hc2
    have e2 : ((((abelRev true rest (List.map F rest)).2.2.1 : ℕ) : ℝ) + ((F c : ℕ) : ℝ)) / D =
        (((abelRev true rest (List.map F rest)).2.2.1 : ℕ) : ℝ) / D + ((F c : ℕ) : ℝ) / D := by ring
    rw [e2]
    linarith
set_option maxHeartbeats 2000000 in
theorem abel_exact_full (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hg : gridEx m cells = true)
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤ ((abelRev true cells (cells.map F)).2.2.1 : ℝ) / D := by
  unfold gridEx at hg
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.sub_eq] at hg
  obtain ⟨hl, hex⟩ := hg
  have h := abel_exact_sound m hm f F cells 0 hex (by omega) hcell
  have e : 0 + 1 + cells.length = m := by omega
  rw [e] at h
  simpa using h
set_option maxHeartbeats 2000000 in
theorem okII_real {p q m2 Sb J2c Fn Fd : ℕ} (hq : 0 < q) (hFd : 0 < Fd)
    (hok : 8 * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn)
    {τ m F : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 < m) (hm : m ≤ m2) (hF : (Fn : ℝ) / Fd ≤ F) :
    τ ^ 2 * m * Sb / (24 * D) + J2c / D < (1 + 1 / m) * F / 8 := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hFdR : (0 : ℝ) < Fd := by exact_mod_cast hFd
  have hm2 : (0 : ℝ) < m2 := lt_of_lt_of_le hm0 hm
  have hokR : (8 : ℝ) * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn := by
    exact_mod_cast hok
  have hpq0 : (0 : ℝ) ≤ (p : ℝ) / q := le_trans hτ0 hτ
  have h1 : τ ^ 2 * m ≤ ((p : ℝ) / q) ^ 2 * m2 :=
    mul_le_mul (pow_le_pow_left₀ hτ0 hτ 2) hm hm0.le (sq_nonneg _)
  have h2 : τ ^ 2 * m * Sb / (24 * D) ≤ ((p : ℝ) / q) ^ 2 * m2 * Sb / (24 * D) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (by positivity)
  have eL : ((p : ℝ) / q) ^ 2 * m2 * Sb / (24 * D) + J2c / D =
      ((p : ℝ) * p * (m2 * Sb) + 24 * ((q : ℝ) * q) * J2c) / (24 * ((q : ℝ) * q) * D) := by
    first | (field_simp; ring) | field_simp
  have eR : (1 + 1 / (m2 : ℝ)) * ((Fn : ℝ) / Fd) / 8 = ((m2 : ℝ) + 1) * Fn / (8 * m2 * Fd) := by
    field_simp
  have key : ((p : ℝ) * p * (m2 * Sb) + 24 * ((q : ℝ) * q) * J2c) / (24 * ((q : ℝ) * q) * D) < ((m2 : ℝ) + 1) * Fn / (8 * m2 * Fd) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : (1 + 1 / (m2 : ℝ)) * ((Fn : ℝ) / Fd) / 8 ≤ (1 + 1 / m) * F / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul _ hF (by positivity) (by positivity)
    have := one_div_le_one_div_of_le hm0 hm
    linarith
  linarith
set_option maxHeartbeats 2000000 in
theorem okI_real {p q m2 Sb Dn eb : ℕ} (hq : 0 < q) (hp : 0 < p) (hDn : 0 < Dn)
    (hok : 2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - eb) * Dn)) (heb : eb < D)
    {τ m E : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 ≤ m) (hm : m ≤ m2) (hE : (D : ℝ) * E ≤ eb) :
    τ ^ 2 * m ^ 2 * Sb / (24 * D) < (1 - E) / (2 * ((p : ℝ) / q)) * Dn / D := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hDnR : (0 : ℝ) < Dn := by exact_mod_cast hDn
  have hebR : (eb : ℝ) < D := by exact_mod_cast heb
  have hsub : ((D - eb : ℕ) : ℝ) = (D : ℝ) - eb := by rw [Nat.cast_sub heb.le]
  have hokR : (2 : ℝ) * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * (((D : ℝ) - eb) * Dn) := by
    have := (show ((2 * p ^ 3 * (m2 * m2) * (Sb * D) : ℕ) : ℝ) < ((24 * q ^ 3 * ((D - eb) * Dn) : ℕ) : ℝ) by exact_mod_cast hok)
    push_cast [hsub] at this
    linarith
  have h1 : τ ^ 2 * m ^ 2 ≤ ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hτ0 hτ 2) (pow_le_pow_left₀ hm0 hm 2) (sq_nonneg _) (sq_nonneg _)
  have h2 : τ ^ 2 * m ^ 2 * Sb / (24 * D) ≤ ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (by positivity)
  have hE' : ((D : ℝ) - eb) / D ≤ 1 - E := by
    rw [div_le_iff₀ hD]; nlinarith
  have h3 : ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D ≤ (1 - E) / (2 * ((p : ℝ) / q)) * Dn / D := by
    apply div_le_div_of_nonneg_right _ hD.le
    apply mul_le_mul_of_nonneg_right _ hDnR.le
    exact div_le_div_of_nonneg_right hE' (by positivity)
  have key : ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) < ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D := by
    have e1 : ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) = (p : ℝ) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * q ^ 2 * D) := by
      field_simp
    have e2 : ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D = q * (((D : ℝ) - eb) * Dn) / (2 * p * D * D) := by
      field_simp
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith
noncomputable def Vnf (m s κ : ℝ) : ℝ := (1 - κ ^ 2) / (4 * ((s1f s + skf s κ) * skf s κ)) + 2 / 25 * (1 / m)
noncomputable def vsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * (Vnf m s κ * Vnf m s κ)
set_option maxHeartbeats 2000000 in
lemma mem_C4 : Mem 4 C4 := by have := mem_cq 4 1 (by norm_num); unfold C4; simpa using this
set_option maxHeartbeats 2000000 in
lemma Vnf_nonneg (m s κ : ℝ) (hm : 0 < m) (hκ : κ ^ 2 ≤ 1) : 0 ≤ Vnf m s κ := by
  unfold Vnf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have : 0 ≤ (1 - κ ^ 2) / (4 * ((s1f s + skf s κ) * skf s κ)) := div_nonneg (by linarith) (by positivity)
  have : 0 ≤ 2 / 25 * (1 / m) := by positivity
  linarith
def ptVv (S1 S2 mc m2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul (iadd (isub ONE (c.1, c.2.1)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
    (imul (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D))))
      (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D)))))).2
set_option maxHeartbeats 2000000 in
lemma ptLists_Vv (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 : ℕ) :
    (ptLists cells S1 S2 mc m1 m2).map (fun y => y.1) = cells.map (ptVv S1 S2 mc m2) := by
  unfold ptLists
  simp only [List.map_map]
  rfl
set_option maxHeartbeats 2000000 in
lemma ptVv_ge {S1 S2 mc m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1) :
    vsum m s κ * D ≤ (ptVv S1 S2 mc m2 c : ℝ) := by
  have hiM : Mem (1 / m) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hm hMlo hM
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul (S1, S2) (S1, S2)))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hs2)
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))) := mem_sub' hκ2 mem_ONE hk2
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hden : Mem (4 * ((s1f s + skf s κ) * skf s κ))
      (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
        (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))) :=
    mem_mul (by norm_num) (by positivity) mem_C4 (mem_mul (by positivity) h2.le (mem_add hs1 hsk) hsk)
  have hdlo : 0 < (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
        (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))).1 := by
    have hC4 : D ≤ C4.1 := by decide
    have ha : D ≤ (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))).1 :=
      le_trans (D_le_isq_one_add _) (Nat.le_add_right _ _)
    exact lt_of_lt_of_le D_posN (imul_lo_ge _ _ hC4 (imul_lo_ge _ _ ha (D_le_isq_one_add _)))
  have hq := mem_div (by linarith) (by positivity) hdlo hom hden
  have hVn : Mem (Vnf m s κ) (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D)))) :=
    mem_add hq (mem_mul (by norm_num) (div_pos one_pos hm).le mem_C008 hiM)
  have hV0 := Vnf_nonneg m s κ hm hκ2
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (c.1, c.2.1)) (iinv (Nat.mul mc D, Nat.mul m2 D))) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have h := mem_mul hW0 (mul_nonneg hV0 hV0) hW (mem_mul hV0 hV0 hVn hVn)
  exact h.2
set_option maxHeartbeats 2000000 in
theorem pointSa_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 ≤
      (m : ℝ) ^ 4 * (saOf false cells ((ptLists cells S1 S2 mc m1 m2).map (fun y => y.1)) mc : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  rw [ptLists_Vv]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      vsum m s ((k : ℝ) / m) ≤ ((ptVv S1 S2 mc m2 c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have h := ptVv_ge (c := c) hs hκ0 hκ1 hmR hS ⟨h1, h2⟩ hM hMlo
    rw [le_div_iff₀ hD]; exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (vsum m s) (ptVv S1 S2 mc m2) cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (vsum m s) cells (cells.map (ptVv S1 S2 mc m2)) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map (ptVv S1 S2 mc m2))
  set A : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.2.2 with hQn
  set P : ℕ := (abel false cells (cells.map (ptVv S1 S2 mc m2))).1 with hPdef
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 =
      (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, vsum m s ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold vsum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    first | (field_simp; ring) | field_simp | ring
  rw [hsum]
  have esa : saOf false cells (cells.map (ptVv S1 S2 mc m2)) mc = Nat.add P (cdiv (Nat.sub Qp Qn) mc) := rfl
  rw [esa, Nat.add_eq, Nat.sub_eq, Nat.cast_add]
  have hc : ((Qp : ℝ) - Qn) / m ≤ (cdiv (Qp - Qn) mc : ℝ) := by
    rcases le_total Qn Qp with hq | hq
    · have h1 := le_cdiv (Qp - Qn) mc (by omega)
      have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
      rw [hQ] at h1
      have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
      have h2 : ((Qp : ℝ) - Qn) / m ≤ ((Qp : ℝ) - Qn) / mc :=
        div_le_div_of_nonneg_left hQ0 (by exact_mod_cast (show 0 < mc by omega)) (by exact_mod_cast hlo)
      linarith
    · have : ((Qp : ℝ) - Qn) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by have : (Qp : ℝ) ≤ Qn := (by exact_mod_cast hq); linarith) hmR.le
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cdiv (Qp - Qn) mc : ℝ))]
  have key : (m : ℝ) * A / D + Qp - Qn ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) := by
    have h1 : (m : ℝ) * A / D ≤ (m : ℝ) * P := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hP hmR.le
    have h2 : ((Qp : ℝ) - Qn) ≤ (m : ℝ) * (cdiv (Qp - Qn) mc : ℝ) := by
      rw [div_le_iff₀ hmR] at hc; linarith
    nlinarith
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  calc (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, vsum m s ((k : ℝ) / m) ≤ (m : ℝ) ^ 3 * (((m : ℝ) * A / D + Qp - Qn) / D) :=
        mul_le_mul_of_nonneg_left hab hm3
    _ ≤ (m : ℝ) ^ 3 * ((m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) / D) := by
        apply mul_le_mul_of_nonneg_left _ hm3
        exact div_le_div_of_nonneg_right key hD.le
    _ = (m : ℝ) ^ 4 * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) / D := by ring
set_option maxHeartbeats 2000000 in
lemma chi_tangent (τ x y : ℝ) :
    (τ - τ * Real.exp (-(τ * y))) / 2 * (x - y) ≤ (τ * x - 1 + Real.exp (-(τ * x))) / 2 - (τ * y - 1 + Real.exp (-(τ * y))) / 2 := by
  have h1 : 1 + (-(τ * (x - y))) ≤ Real.exp (-(τ * (x - y))) := by
    have := Real.add_one_le_exp (-(τ * (x - y))); linarith
  have hA := Real.exp_pos (-(τ * y))
  have h2 : Real.exp (-(τ * x)) = Real.exp (-(τ * y)) * Real.exp (-(τ * (x - y))) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(τ * y)) * (1 + (-(τ * (x - y)))) ≤ Real.exp (-(τ * y)) * Real.exp (-(τ * (x - y))) :=
    mul_le_mul_of_nonneg_left h1 hA.le
  rw [h2]
  nlinarith
set_option maxHeartbeats 2000000 in
lemma chid_ratio (τ Y e : ℝ) (hτ : 0 ≤ τ) (hY : 0 < Y) (he : 0 ≤ e) :
    Y * (1 - Real.exp (-(τ * (Y + e)))) ≤ (Y + e) * (1 - Real.exp (-(τ * Y))) := by
  set A := Real.exp (-(τ * Y)) with hAdef
  set B := Real.exp (-(τ * e)) with hBdef
  have hA := Real.exp_pos (-(τ * Y))
  have hAB : Real.exp (-(τ * (Y + e))) = A * B := by rw [hAdef, hBdef, ← Real.exp_add]; ring_nf
  have hB1 : 1 - B ≤ τ * e := by have := Real.add_one_le_exp (-(τ * e)); rw [hBdef]; linarith
  have hEA : A * Real.exp (τ * Y) = 1 := by rw [hAdef, ← Real.exp_add]; simp
  have hA1 : A * (τ * Y) ≤ 1 - A := by
    have := Real.add_one_le_exp (τ * Y)
    have := mul_le_mul_of_nonneg_left this hA.le
    nlinarith
  rw [hAB]
  have k1 : e * (A * (τ * Y)) ≤ e * (1 - A) := mul_le_mul_of_nonneg_left hA1 he
  have k2 : Y * A * (1 - B) ≤ Y * A * (τ * e) := mul_le_mul_of_nonneg_left hB1 (by positivity)
  nlinarith
set_option maxHeartbeats 2000000 in
lemma cosh_le_ratio (τ X M : ℝ) :
    Real.cosh (τ * X) ≤ Real.cosh (τ * M) * (Real.exp (-(τ * (M - X))) * (1 + Real.exp (-(2 * τ * X)))) := by
  have hcM : Real.cosh (τ * M) * Real.exp (-(τ * M)) = (1 + Real.exp (-(2 * τ * M))) / 2 := by
    rw [Real.cosh_eq]
    have e1 : Real.exp (τ * M) * Real.exp (-(τ * M)) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(τ * M)) * Real.exp (-(τ * M)) = Real.exp (-(2 * τ * M)) := by rw [← Real.exp_add]; ring_nf
    linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2
  have hR : Real.cosh (τ * M) * (Real.exp (-(τ * (M - X))) * (1 + Real.exp (-(2 * τ * X)))) =
      (Real.cosh (τ * M) * Real.exp (-(τ * M))) * (2 * Real.cosh (τ * X)) := by
    rw [Real.cosh_eq (τ * X)]
    have e3 : Real.exp (-(τ * (M - X))) = Real.exp (-(τ * M)) * Real.exp (τ * X) := by rw [← Real.exp_add]; ring_nf
    have e4 : Real.exp (τ * X) * Real.exp (-(2 * τ * X)) = Real.exp (-(τ * X)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    linear_combination (Real.cosh (τ * M) * Real.exp (-(τ * M))) * e4
  rw [hR, hcM]
  have h0 : 0 ≤ Real.exp (-(2 * τ * M)) := (Real.exp_pos _).le
  have hc : 0 ≤ Real.cosh (τ * X) := (Real.cosh_pos _).le
  nlinarith
set_option maxHeartbeats 2000000 in
lemma two_le_cosh_mul (x : ℝ) : 2 ≤ Real.cosh x * (4 * Real.exp (-x)) := by
  rw [Real.cosh_eq]
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 0 ≤ Real.exp (-x) * Real.exp (-x) := by positivity
  nlinarith
set_option maxHeartbeats 2000000 in
lemma nf_le (s κ : ℝ) (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : nf s κ ≤ 1 - κ := by
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  rw [div_le_iff₀ (by positivity)]
  have hs1 : s ≤ s1f s := by
    unfold s1f; calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hsk : s * κ ≤ skf s κ := by
    unfold skf; calc s * κ = Real.sqrt ((s * κ) ^ 2) := (Real.sqrt_sq (mul_nonneg hs hκ0)).symm
      _ ≤ Real.sqrt (1 + s ^ 2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hk : 0 ≤ 1 - κ := by linarith
  have : s * (1 + κ) ≤ s1f s + skf s κ := by nlinarith
  nlinarith
set_option maxHeartbeats 2000000 in
lemma isk2f_le_one (s κ : ℝ) : isk2f s κ ≤ 1 := by
  unfold isk2f
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg s, sq_nonneg κ, mul_nonneg (sq_nonneg s) (sq_nonneg κ)]
set_option maxHeartbeats 2000000 in
lemma X_le_half (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s : ℝ) (hs : 0 ≤ s) :
    Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ≤ (m : ℝ) / 2 - 1 / 8 := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; linarith
  have hn := nf_le s κ hs hκ0 hκ1
  have hn0 : 0 ≤ nf s κ := nf_nonneg s κ hs (by nlinarith)
  have hi := isk2f_le_one s κ
  have hi0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  have hY : Ytf m s κ ≤ (1 - κ) * ((m : ℝ) / 2 + 1 / 4) := by
    unfold Ytf
    have h1 : (m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4) ≤ (m : ℝ) / 2 + 1 / 4 := by linarith
    have h2 : 0 ≤ (m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4) := by positivity
    calc nf s κ * ((m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4)) ≤ (1 - κ) * ((m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4)) :=
          mul_le_mul_of_nonneg_right hn h2
      _ ≤ (1 - κ) * ((m : ℝ) / 2 + 1 / 4) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hYk : (1 - κ) * ((m : ℝ) / 2 + 1 / 4) ≤ (m : ℝ) / 2 - 1 / 4 := by
    rw [hκ]
    have e : (1 - (k : ℝ) / m) * ((m : ℝ) / 2 + 1 / 4) = ((m : ℝ) - k) / 2 + ((m : ℝ) - k) / (4 * m) := by
      first | (field_simp; ring) | field_simp
    rw [e]
    have h3 : ((m : ℝ) - k) / (4 * m) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have he : ef m s κ ≤ 1 / 8 := by
    unfold ef iRf
    have h2 := skf_pos s κ
    have hsk : s * κ ≤ skf s κ := by
      unfold skf; calc s * κ = Real.sqrt ((s * κ) ^ 2) := (Real.sqrt_sq (mul_nonneg hs hκ0)).symm
        _ ≤ Real.sqrt (1 + s ^ 2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h4 : s / skf s κ * (1 / (m : ℝ)) ≤ 1 / k := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : s * k = s * κ * m := by rw [hκ]; field_simp
      rw [this]
      nlinarith
    have h5 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by positivity)]; exact hkR
    nlinarith
  linarith
def Up (x : ℝ) (a : I) : Prop := x * D ≤ a.2
set_option maxHeartbeats 2000000 in
lemma up_of_mem {x : ℝ} {a : I} (h : Mem x a) : Up x a := h.2
set_option maxHeartbeats 2000000 in
lemma lo_of_mem {x : ℝ} {a : I} (h : Mem x a) : Lo x a := h.1
set_option maxHeartbeats 2000000 in
lemma up_add {x y : ℝ} {a b : I} (hx : Up x a) (hy : Up y b) : Up (x + y) (iadd a b) := by
  unfold Up at *; simp only [iadd, Nat.add_eq, Nat.cast_add]; linarith
set_option maxHeartbeats 2000000 in
lemma up_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Up x a) (hy : Up y b) : Up (x * y) (imul a b) := by
  unfold Up at *
  have hD := D_pos
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have hyD : 0 ≤ y * D := mul_nonneg hy0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD.ne']; ring
  simp only [imul, Nat.mul_eq, Nat.add_eq]
  calc x * y * D = x * D * (y * D) / D := e.symm
    _ ≤ (a.2 : ℝ) * b.2 / D := by
        rw [div_le_div_iff_of_pos_right hD]
        exact mul_le_mul hx hy hyD (le_trans hxD hx)
    _ = ((a.2 * b.2 : ℕ) : ℝ) / D := by push_cast; ring
    _ ≤ _ := le_ceil_divD _
set_option maxHeartbeats 2000000 in
lemma up_sub {x y : ℝ} {a b : I} (hx : Up x a) (hy : Lo y b) : Up (x - y) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.1 a.2 with h | h
  · rw [Nat.cast_sub h, sub_mul]; linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a.2 : ℝ) ≤ b.1 := by exact_mod_cast h
    nlinarith
set_option maxHeartbeats 2000000 in
lemma lo_sub {x y : ℝ} {a b : I} (hxy : y ≤ x) (hx : Lo x a) (hy : Up y b) : Lo (x - y) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.2 a.1 with h | h
  · rw [Nat.cast_sub h, sub_mul]; linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (by linarith) hD.le
set_option maxHeartbeats 2000000 in
lemma lo_div {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hx : Lo x a) (hy : Up y b) : Lo (x / y) (idiv a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [idiv, Nat.mul_eq]
  have hb2 : (0 : ℝ) < b.2 := lt_of_lt_of_le (mul_pos hy0 hD) hy
  calc ((a.1 * D / b.2 : ℕ) : ℝ) ≤ ((a.1 * D : ℕ) : ℝ) / b.2 := Nat.cast_div_le
    _ = (a.1 : ℝ) * D / b.2 := by push_cast; ring
    _ ≤ x / y * D := by
        rw [div_le_iff₀ hb2]
        have hq : 0 ≤ x / y * D := mul_nonneg (div_nonneg hx0 hy0.le) hD.le
        have hy0' : y ≠ 0 := hy0.ne'
        calc (a.1 : ℝ) * D ≤ x * D * D := mul_le_mul_of_nonneg_right hx hD.le
          _ = x / y * D * (y * D) := by field_simp
          _ ≤ x / y * D * b.2 := mul_le_mul_of_nonneg_left hy hq
set_option maxHeartbeats 2000000 in
lemma expnegUp_ub (z : ℕ) (x : ℝ) (hz : (z : ℝ) ≤ x * D) : Up (Real.exp (-x)) (expnegUp z, expnegUp z) := by
  have hD := D_pos
  have h := expnegUp_ge z
  have h1 : (z : ℝ) / D ≤ x := by rw [div_le_iff₀ hD]; exact hz
  have h2 : Real.exp (-x) ≤ Real.exp (-((z : ℝ) / D)) := Real.exp_le_exp.mpr (by linarith)
  show Real.exp (-x) * D ≤ (expnegUp z : ℝ)
  nlinarith [Real.exp_pos (-x)]
noncomputable def ddsum (m s κ τ : ℝ) : ℝ :=
  2 * (1 - κ * (m / (m + 1))) * (Real.exp (-(τ * (m * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) *
    (1 + Real.exp (-(2 * τ * (Ytf m s κ + ef m s κ)))))
set_option maxHeartbeats 2000000 in
lemma up_ONE : Up 1 ONE := by unfold Up ONE; simp
set_option maxHeartbeats 2000000 in
lemma lo_ONE : Lo 1 ONE := by unfold Lo ONE; simp
def ddU (S1 S2 mc m2 tp tq : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul (imul C2 (isub ONE (imul (c.1, c.2.1) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)))))
    (imul (expnegUp (imul (cq tp tq) (isub (isub (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
        (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1))
          (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
            (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)))
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1,
      expnegUp (imul (cq tp tq) (isub (isub (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
        (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1))
          (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
            (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)))
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1)
      (iadd ONE (expnegUp (imul (imul C2 (cq tp tq)) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1,
        expnegUp (imul (imul C2 (cq tp tq)) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1)))).2
set_option maxHeartbeats 2000000 in
lemma ddU_ge {S1 S2 mc m2 tp tq : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (htq : 0 < tq)
    {s : ℝ} (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hK : Mem ((k : ℝ) / m) (c.1, c.2.1))
    (hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1) :
    ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) * D ≤ (ddU S1 S2 mc m2 tp tq c : ℝ) := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; exact_mod_cast hkm.le
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  have hH := hoist_ok hs hS
  obtain ⟨hn, _, hisk, hY, he⟩ := prof2_mem hs hκ0 hκ1 hmR hS hK hM hiM hH
  set τ : ℝ := (tp : ℝ) / tq with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hT : Mem τ (cq tp tq) := mem_cq tp tq htq
  have hn0 := nf_nonneg s κ hs hκ2
  have hn1 : nf s κ ≤ 1 := le_trans (nf_le s κ hs hκ0 hκ1) (by linarith)
  have hi0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  have he0 := ef_nonneg m s κ hmR hs
  have hY0 := Ytf_nonneg m s κ hmR hs hκ2
  have hX := X_le_half m k hk1 hkm s hs
  have eG : (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ = (m : ℝ) / 2 - (Ytf m s κ + ef m s κ) := by
    unfold Ytf; ring
  have hG : 1 / 8 ≤ (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ := by rw [eG]; linarith
  have hA : Lo ((m : ℝ) * (1 / 2) * (1 - nf s κ)) (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
      (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1)) :=
    lo_mul (by positivity) (by linarith) (lo_mul hmR.le (by norm_num) (lo_of_mem hM) (lo_of_mem mem_HALF))
      (lo_sub hn1 lo_ONE (up_of_mem hn))
  have hB : Up (nf s κ * (isk2f s κ * (1 / 4))) (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
      (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)) :=
    up_mul hn0 (by positivity) (up_of_mem hn) (up_mul hi0 (by norm_num) (up_of_mem hisk) (up_of_mem mem_QUARTER))
  have hAB := lo_sub (by linarith) hA hB
  have hGp := lo_sub (by linarith) hAB (up_of_mem he)
  have hE1 := expnegUp_ub _ (τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))
    (lo_mul hτ0 (by linarith) (lo_of_mem hT) hGp)
  have hXlo : Lo (Ytf m s κ + ef m s κ) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
      (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1) :=
    lo_add (lo_of_mem hY) (lo_of_mem he)
  have hE2 := expnegUp_ub _ (2 * τ * (Ytf m s κ + ef m s κ))
    (lo_mul (by positivity) (by linarith) (lo_mul (by norm_num) hτ0 (lo_of_mem mem_C2) (lo_of_mem hT)) hXlo)
  have hmm : Lo ((m : ℝ) / ((m : ℝ) + 1)) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)) :=
    lo_div hmR.le (by positivity) (lo_of_mem hM) (up_add (up_of_mem hM) up_ONE)
  have hW2 : Up (1 - κ * ((m : ℝ) / ((m : ℝ) + 1)))
      (isub ONE (imul (c.1, c.2.1) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)))) :=
    up_sub up_ONE (lo_mul hκ0 (by positivity) (lo_of_mem hK) hmm)
  have hW20 : 0 ≤ 1 - κ * ((m : ℝ) / ((m : ℝ) + 1)) := by
    have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hE10 := (Real.exp_pos (-(τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ)))).le
  have hE20 := (Real.exp_pos (-(2 * τ * (Ytf m s κ + ef m s κ)))).le
  have h1 := up_mul (by norm_num) hW20 (up_of_mem mem_C2) hW2
  have h2 := up_mul hE10 (by linarith) hE1 (up_add up_ONE hE2)
  have h := up_mul (mul_nonneg (by norm_num) hW20) (by positivity) h1 h2
  exact h
set_option maxHeartbeats 2000000 in
lemma ddOK_eq (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq : ℕ) :
    ddOK false cells S1 S2 mc m2 tp tq =
      Nat.blt (Nat.add (Nat.add (Nat.mul (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).1 m2)
          (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1)
        (cdiv (Nat.mul 4 (expnegUp (imul (cq tp tq) (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1)) (Nat.add mc 1)))
        (Nat.add D (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2) := rfl
set_option maxHeartbeats 2000000 in
lemma ddsum_anti (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s : ℝ) (hs : 0 ≤ s) {τ τ' : ℝ} (hτ : τ' ≤ τ) :
    ddsum m s ((k : ℝ) / m) τ ≤ ddsum m s ((k : ℝ) / m) τ' := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; exact_mod_cast hkm.le
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hX := X_le_half m k hk1 hkm s hs
  have eG : (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ = (m : ℝ) / 2 - (Ytf m s κ + ef m s κ) := by
    unfold Ytf; ring
  have hG : 0 ≤ (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ := by rw [eG]; linarith
  have hX0 : 0 ≤ Ytf m s κ + ef m s κ := add_nonneg (Ytf_nonneg m s κ hmR hs hκ2) (ef_nonneg m s κ hmR hs)
  have hW : 0 ≤ 1 - κ * ((m : ℝ) / ((m : ℝ) + 1)) := by
    have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  unfold ddsum
  have h1 : Real.exp (-(τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) ≤
      Real.exp (-(τ' * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(2 * τ * (Ytf m s κ + ef m s κ))) ≤ Real.exp (-(2 * τ' * (Ytf m s κ + ef m s κ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hp := Real.exp_pos (-(τ' * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ)))
  have hq := Real.exp_pos (-(2 * τ * (Ytf m s κ + ef m s κ)))
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply mul_le_mul h1 (by linarith) (by linarith) hp.le
set_option maxHeartbeats 2000000 in
theorem dd_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (htq : 0 < tq) (hg : gridOK1 m2 cells = true) (hdd : ddOK false cells S1 S2 mc m2 tp tq = true)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (τ : ℝ) (hτ : (tp : ℝ) / tq ≤ τ) :
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))) + 2 <
      ((m : ℝ) + 1) * Real.cosh (τ * ((m : ℝ) / 2)) := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτD0 : (0 : ℝ) ≤ (tp : ℝ) / tq := by positivity
  have hτ0 : 0 ≤ τ := le_trans hτD0 hτ
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) ≤ ((ddU S1 S2 mc m2 tp tq c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have h := ddU_ge (tp := tp) (c := c) m k hk.1 hk.2 htq hs hS ⟨h1, h2⟩ hM hMlo
    rw [le_div_iff₀ hD]; exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (fun κ => ddsum m s κ ((tp : ℝ) / tq)) (ddU S1 S2 mc m2 tp tq) cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (fun κ => ddsum m s κ ((tp : ℝ) / tq)) cells (cells.map (ddU S1 S2 mc m2 tp tq)) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map (ddU S1 S2 mc m2 tp tq))
  rw [ddOK_eq] at hdd
  simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hdd
  set A : ℕ := (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1 with hA
  set P : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).1 with hPdef
  set Qp : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1 with hQp
  set Qn : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2 with hQn
  have eQp : (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2.1 = Qp := (abel_snd _ _).symm
  have eQn : (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2.2 = Qn := (abel_thd _ _).symm
  rw [eQp, eQn] at hab
  set tl : ℕ := expnegUp (imul (cq tp tq) (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1 with htl
  have hddR : (P : ℝ) * m2 + Qp + (cdiv (4 * tl) (mc + 1) : ℝ) < D + Qn := by exact_mod_cast hdd
  have hmc0 : (0 : ℝ) < mc := by exact_mod_cast (show 0 < mc by omega)
  have hTl : Up (Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2))))) (tl, tl) := by
    rw [htl]
    apply expnegUp_ub
    have hmcI : Lo (mc : ℝ) (Nat.mul mc D, Nat.mul mc D) := by
      show ((Nat.mul mc D : ℕ) : ℝ) ≤ (mc : ℝ) * D
      exact le_of_eq (by rw [Nat.mul_eq, Nat.cast_mul])
    exact lo_mul hτD0 (by positivity) (lo_of_mem (mem_cq tp tq htq)) (lo_mul hmc0.le (by norm_num) hmcI (lo_of_mem mem_HALF))
  have hcd := le_cdiv (4 * tl) (mc + 1) (by omega)
  have hlo' : (mc : ℝ) ≤ m := by exact_mod_cast hlo
  have htail : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤ (cdiv (4 * tl) (mc + 1) : ℝ) / D := by
    have h1 : Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2)))) * D ≤ tl := hTl
    have hE := Real.exp_pos (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2))))
    have hE' : Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) ≤ Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2)))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have s1 : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤
        4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((mc : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have s2 : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((mc : ℝ) + 1) ≤ 4 * (tl : ℝ) / (((mc : ℝ) + 1) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) * D ≤ 4 * (tl : ℝ) := by nlinarith
      nlinarith
    have s3 : 4 * (tl : ℝ) / (((mc : ℝ) + 1) * D) = ((4 * tl : ℕ) : ℝ) / ((mc + 1 : ℕ) : ℝ) / D := by
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      have hmc1 : (mc : ℝ) + 1 ≠ 0 := by positivity
      push_cast; rw [div_div]
    have s4 : ((4 * tl : ℕ) : ℝ) / ((mc + 1 : ℕ) : ℝ) / D ≤ (cdiv (4 * tl) (mc + 1) : ℝ) / D :=
      div_le_div_of_nonneg_right hcd hD.le
    linarith
  have hsumD : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) ≤ ((m2 : ℝ) * P + Qp - Qn) / D := by
    have h1 : (m : ℝ) * A / D ≤ (m2 : ℝ) * P := by
      have hm2 : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
      have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      calc (m : ℝ) * A / D = (m : ℝ) * ((A : ℝ) / D) := by ring
        _ ≤ (m : ℝ) * P := mul_le_mul_of_nonneg_left hP hmR.le
        _ ≤ (m2 : ℝ) * P := mul_le_mul_of_nonneg_right hm2 hP0
    calc _ ≤ ((m : ℝ) * A / D + Qp - Qn) / D := hab
      _ ≤ ((m2 : ℝ) * P + Qp - Qn) / D := by apply div_le_div_of_nonneg_right _ hD.le; linarith
  have hlt1 : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) +
      4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) < 1 := by
    have : ((m2 : ℝ) * P + Qp - Qn) / D + (cdiv (4 * tl) (mc + 1) : ℝ) / D < 1 := by
      rw [← add_div, div_lt_one hD]; linarith
    linarith
  have hmono : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ ≤ ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) := by
    apply Finset.sum_le_sum; intro k hk; rw [Finset.mem_Ico] at hk
    exact ddsum_anti m k hk.1 hk.2 s hs hτ
  have htail2 : 4 * Real.exp (-(τ * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤ 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Real.exp_le_exp.mpr (show -(τ * ((m : ℝ) * (1 / 2))) ≤ -((tp : ℝ) / tq * ((m : ℝ) * (1 / 2))) by nlinarith)
    linarith
  have hfin : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ + 4 * Real.exp (-(τ * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) < 1 := by
    linarith
  have eM : (m : ℝ) * (1 / 2) = (m : ℝ) / 2 := by ring
  rw [eM] at hfin
  set M : ℝ := (m : ℝ) / 2 with hMdef
  have hcM := Real.cosh_pos (τ * M)
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ∀ k ∈ Finset.Ico 1 m, 2 * (((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)))) ≤
      ((m : ℝ) + 1) * Real.cosh (τ * M) * ddsum m s ((k : ℝ) / m) τ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hX := cosh_le_ratio τ (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)) M
    have eG : (m : ℝ) * (1 / 2) * (1 - nf s ((k : ℝ) / m)) - nf s ((k : ℝ) / m) * (isk2f s ((k : ℝ) / m) * (1 / 4)) - ef m s ((k : ℝ) / m) =
        M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)) := by rw [hMdef]; unfold Ytf; ring
    have eW : ((m : ℝ) + 1) * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1))) = (m : ℝ) + 1 - k := by
      first | (field_simp; ring) | field_simp
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    unfold ddsum
    rw [eG]
    have e2 : ((m : ℝ) + 1) * Real.cosh (τ * M) * (2 * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1))) *
        (Real.exp (-(τ * (M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))) *
          (1 + Real.exp (-(2 * τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))))) =
        2 * (((m : ℝ) + 1) * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1)))) *
          (Real.cosh (τ * M) * (Real.exp (-(τ * (M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))) *
            (1 + Real.exp (-(2 * τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))))) := by ring
    rw [e2, eW]
    have := mul_le_mul_of_nonneg_left hX hk0
    nlinarith
  have hsum : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))) ≤
      ((m : ℝ) + 1) * Real.cosh (τ * M) * ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum key
  have h2 := two_le_cosh_mul (τ * M)
  have hN' : (m : ℝ) + 1 ≠ 0 := hN.ne'
  have e3 : ((m : ℝ) + 1) * Real.cosh (τ * M) * (4 * Real.exp (-(τ * M)) / ((m : ℝ) + 1)) = Real.cosh (τ * M) * (4 * Real.exp (-(τ * M))) := by
    field_simp
  have hpos : 0 < ((m : ℝ) + 1) * Real.cosh (τ * M) := mul_pos hN hcM
  have h3 := mul_lt_mul_of_pos_left hfin hpos
  rw [mul_add, e3, mul_one] at h3
  linarith
set_option maxHeartbeats 2000000 in
lemma cont_s1f : Continuous s1f := by
  unfold s1f; exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
set_option maxHeartbeats 2000000 in
lemma cont_skf (κ : ℝ) : Continuous (fun s => skf s κ) := by
  unfold skf; exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_id.pow 2).mul continuous_const))
set_option maxHeartbeats 2000000 in
lemma cont_nf (κ : ℝ) : Continuous (fun s => nf s κ) := by
  unfold nf
  exact (continuous_id.mul continuous_const).div (cont_s1f.add (cont_skf κ)) (fun s => (add_pos (s1f_pos s) (skf_pos s κ)).ne')
set_option maxHeartbeats 2000000 in
lemma cont_iRf (κ : ℝ) : Continuous (fun s => iRf s κ) := by
  unfold iRf; exact continuous_id.div (cont_skf κ) (fun s => (skf_pos s κ).ne')
set_option maxHeartbeats 2000000 in
lemma cont_isk2f (κ : ℝ) : Continuous (fun s => isk2f s κ) := by
  unfold isk2f
  exact continuous_const.div (continuous_const.add ((continuous_id.pow 2).mul continuous_const)) (fun s => by positivity)
set_option maxHeartbeats 2000000 in
lemma cont_Ytf (m κ : ℝ) : Continuous (fun s => Ytf m s κ) := by
  unfold Ytf; exact (cont_nf κ).mul (continuous_const.add ((cont_isk2f κ).mul continuous_const))
set_option maxHeartbeats 2000000 in
lemma cont_ef (m κ : ℝ) : Continuous (fun s => ef m s κ) := by
  unfold ef; exact continuous_const.mul ((cont_iRf κ).mul continuous_const)
set_option maxHeartbeats 2000000 in
lemma cont_g0f (m : ℝ) : Continuous (fun s => g0f m s) := by
  unfold g0f n0f
  exact (continuous_id.div (cont_s1f.add continuous_const) (fun s => (add_pos (s1f_pos s) one_pos).ne')).mul continuous_const
set_option maxHeartbeats 2000000 in
lemma cont_Jf (m : ℕ) : Continuous (fun s => Jf m s) := by
  unfold Jf
  apply Continuous.sub
  · exact continuous_const.mul (continuous_const.sub ((continuous_const.mul (cont_g0f m)).pow 2))
  · apply continuous_const.mul
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (((continuous_const.mul (cont_Ytf m _)).mul (cont_ef m _)).add ((cont_ef m _).pow 2))
set_option maxHeartbeats 2000000 in
lemma Jh_intervalIntegrable (m : ℕ) (hm : 0 < m) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b := by
  have hc : Continuous (fun u => Jf m (Real.sinh (u / 2))) :=
    (cont_Jf m).comp (Real.continuous_sinh.comp (continuous_id.div_const 2))
  have hI : IntervalIntegrable (fun u => Jf m (Real.sinh (u / 2))) MeasureTheory.volume a b := hc.intervalIntegrable a b
  apply hI.congr
  rw [Set.uIoc_of_le hab]
  intro u hu
  exact (Jh_eq m hm u (lt_of_le_of_lt ha hu.1)).symm
set_option maxHeartbeats 2000000 in
lemma integral_ge_of_ge (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (h : ∀ u, a < u → u < b → c ≤ f u) : (b - a) * c ≤ ∫ u in a..b, f u := by
  have hc : IntervalIntegrable (fun _ => c) MeasureTheory.volume a b := intervalIntegrable_const
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab hc hf (fun u hu => h u hu.1 hu.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this
set_option maxHeartbeats 2000000 in
lemma gridEx_cells (m : ℕ) : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (j : ℕ), exAll m j cells = true →
    ∀ c ∈ cells, c.2.2.1 = 0 ∧ c.2.2.2.2 = 0 := by
  intro cells
  induction cells with
  | nil => intro j _ c hc; simp at hc
  | cons c rest ih =>
    intro j hex c' hc'
    have e : exAll m j (c :: rest) = (Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
        Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) rest) := rfl
    rw [e] at hex
    simp only [Bool.and_eq_true, Nat.beq_eq] at hex
    obtain ⟨⟨⟨⟨⟨_, _⟩, h0⟩, _⟩, h2⟩, hr⟩ := hex
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]; exact ⟨h0, h2⟩
    · exact ih (Nat.add j 1) hr c' h
set_option maxHeartbeats 2000000 in
lemma abelRev_true_zero : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ), (∀ c ∈ cells, c.2.2.1 = 0 ∧ c.2.2.2.2 = 0) →
    (abelRev true cells U).2.1 = 0 ∧ (abelRev true cells U).2.2.2 = 0 := by
  intro cells
  induction cells with
  | nil => intro U _; exact ⟨rfl, rfl⟩
  | cons c rest ih =>
    intro U h
    cases U with
    | nil => exact ⟨rfl, rfl⟩
    | cons u us =>
      have hr := ih us (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))
      have hc := h c (List.mem_cons.mpr (Or.inl rfl))
      show Nat.add (abelRev true rest us).2.1 (Nat.mul c.2.2.1 (if true then u else max u (abelRev true rest us).1)) = 0 ∧
        Nat.add (abelRev true rest us).2.2.2 (Nat.mul c.2.2.2.2 (if true then u else max u (abelRev true rest us).1)) = 0
      rw [hc.1, hc.2, hr.1, hr.2]
      simp
set_option maxHeartbeats 2000000 in
theorem abel_exact_generic (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hg : gridEx m cells = true)
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev true cells (cells.map F)).2.1 / D + (abelRev true cells (cells.map F)).2.2.1 - (abelRev true cells (cells.map F)).2.2.2) / D := by
  have h := abel_exact_full m hm f F cells hg hcell
  have hex : exAll m 0 cells = true := by
    unfold gridEx at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hz := abelRev_true_zero cells (cells.map F) (gridEx_cells m cells 0 hex)
  rw [hz.1, hz.2]
  simpa using h
set_option maxHeartbeats 2000000 in
lemma abel_fst_ge_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) :
    ((abelRev ex cells U).2.1 : ℝ) / D ≤ ((abel ex cells U).1 : ℝ) := by
  have h := le_ceil_divD (abelRev ex cells U).2.1
  have e : (abel ex cells U).1 = Nat.div (Nat.add 18446744073709551615 (abelRev ex cells U).2.1) D := rfl
  rw [e]
  simp only [Nat.add_eq]
  exact h
set_option maxHeartbeats 2000000 in
lemma abel_snd_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel ex cells U).2.1 = (abelRev ex cells U).2.2.1 := rfl
set_option maxHeartbeats 2000000 in
lemma abel_thd_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel ex cells U).2.2 = (abelRev ex cells U).2.2.2 := rfl
set_option maxHeartbeats 2000000 in
theorem blockJ_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    (hJ : 0 < (blockVal true cells S1 S2 mc m2).1) :
    ((blockVal true cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1
        (iadd ONE (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1))) QUARTER
  have e : (blockVal true cells S1 S2 mc m2).1 = Nat.sub mainI.1 (corrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Jf_div m hm s]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      jsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_jf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (jsum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr : 2 * (((abel true cells (cells.map Fc)).1 : ℝ) / m + (((abel true cells (cells.map Fc)).2.1 : ℝ) -
      (abel true cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel true cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * (max (1 - g0f m s) 0 * (1 + g0f m s)) * (1 / 4)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h2 := mem_add mem_ONE hg0
    have h3 := mem_mul (le_max_right _ _) (by linarith) hom h2
    have h4 := mem_mul (by linarith) (mul_nonneg (le_max_right _ _) (by linarith)) h1 h3
    have h5 := mem_mul (mul_nonneg (by linarith) (mul_nonneg (le_max_right _ _) (by linarith))) (by norm_num) h4 mem_QUARTER
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
set_option maxHeartbeats 2000000 in
lemma Dbf_div (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < s) :
    Dbf m s / (m : ℝ) ^ 2 = (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) -
      2 * (∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m)) =
      ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) := by
    apply Finset.sum_congr rfl
    intro k _
    unfold dsum ef
    first | (field_simp; ring) | field_simp | ring
  unfold Dbf
  rw [hsum]
  first | (field_simp; ring) | field_simp | ring
set_option maxHeartbeats 2000000 in
theorem blockD_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    (hJ : 0 < (blockVal false cells S1 S2 mc m2).2.1) :
    ((blockVal false cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  have hs : 0 ≤ s := hsp.le
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, hs1⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1) HALF
  have e : (blockVal false cells S1 S2 mc m2).2.1 = Nat.sub mainI.1 (corrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Dbf_div m hm s hsp]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      dsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have hM1 : D ≤ (Nat.mul mc D, Nat.mul m2 D).1 := by
      show D ≤ Nat.mul mc D
      rw [Nat.mul_eq]; exact Nat.le_mul_of_pos_left D (by omega)
    have hiM2 : Mem ((1 / (m : ℝ)) ^ 2) (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) :=
      mem_sq (div_pos one_pos hmR).le hiM
    have h := cellU_df (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      hsp hκ0 hκ1 hmR hS hK hM hM1 hiM hH hg0 hs1 hiM2
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (dsum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (dsum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr : 2 * (((abel false cells (cells.map Fc)).1 : ℝ) / m + (((abel false cells (cells.map Fc)).2.1 : ℝ) -
      (abel false cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel false cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * max (1 - g0f m s) 0 * (1 / 2)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h4 := mem_mul (by linarith) (le_max_right _ _) h1 hom
    have h5 := mem_mul (mul_nonneg (by linarith) (le_max_right _ _)) (by norm_num) h4 mem_HALF
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
noncomputable def Ksf (m : ℕ) (s τ : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((τ * ((m : ℝ) / 2) - 1 + Real.exp (-(τ * ((m : ℝ) / 2)))) / 2 -
      (τ * ((m : ℝ) * (1 / 2) * g0f m s) - 1 + Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s)))) / 2) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m))
set_option maxHeartbeats 2000000 in
theorem Ksf_ge_JII (m : ℕ) (hm : 0 < m) (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 < τ) :
    τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * fJ (τ * m / 2) / 8 - J2f m s) ≤ Ksf m s τ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hY00 : 0 ≤ Y0 := by rw [hY0]; positivity
  have hhalf := chi_half τ m (mul_pos hτ hmR)
  have hY := chi_le τ Y0 hτ.le hY00
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m)) ≤
      τ ^ 2 * (((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    have he0 := ef_nonneg m s ((k : ℝ) / m) hmR hs
    have hd := chid_le τ (Y0 + ef m s ((k : ℝ) / m)) hτ.le (by linarith)
    have h1 : (τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m) ≤
        τ ^ 2 * (Y0 + ef m s ((k : ℝ) / m)) / 2 * ef m s ((k : ℝ) / m) := mul_le_mul_of_nonneg_right hd he0
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    have e : ((m : ℝ) + 1 - k) * (τ ^ 2 * (Y0 + ef m s ((k : ℝ) / m)) / 2 * ef m s ((k : ℝ) / m)) =
        τ ^ 2 * (((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div, ← Finset.mul_sum] at hsum
  unfold Ksf J2f
  rw [← hY0]
  rw [hhalf]
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  set SS : ℝ := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m)) with hSS
  set F : ℝ := fJ (τ * m / 2) with hF
  have hJ : τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * F / 8 - (((m : ℝ) + 1) * Y0 ^ 2 / 4 + SS) / (m : ℝ) ^ 3) =
      ((m : ℝ) + 1) * (τ ^ 2 * (m : ℝ) ^ 2 / 8 * F - τ ^ 2 * Y0 ^ 2 / 4) - 2 * (τ ^ 2 * SS / 2) := by
    first | (field_simp; ring) | field_simp | ring
  rw [hJ]
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY hN]
set_option maxHeartbeats 2000000 in
theorem blockJ2_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    :
    J2f m s ≤ ((blockVal false cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.2
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)) C116
  have e : (blockVal false cells S1 S2 mc m2).2.2.2 = Nat.add mainI.2 (halfCorrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.add mainI.2 (halfCorrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.2))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e]
  have hY0m : Mem ((m : ℝ) * (1 / 2) * g0f m s)
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1) := by
    have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
    exact mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hJ2 : J2f m s = (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) + (∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
    unfold J2f ysum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · first | (field_simp; ring) | field_simp | ring
    · apply Finset.sum_congr rfl; intro k _; first | (field_simp; ring) | field_simp | ring
  rw [hJ2]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ysum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_yf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH hY0m hg00
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (ysum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (ysum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr := halfCorrUp_ge (abel false cells (cells.map Fc)).1 (abel false cells (cells.map Fc)).2.1 (abel false cells (cells.map Fc)).2.2
    mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := halfCorrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : S / (m : ℝ) ^ 2 ≤ (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hab (by positivity)
    have h2 : (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hmain : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) * D ≤ (mainI.2 : ℝ) := by
    have h1 := mem_add mem_ONE hiM
    have h3 := mem_mul hg00 hg00 hg0 hg0
    have h4 := mem_mul (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00) h1 h3
    have h5 := mem_mul (mul_nonneg (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00)) (by norm_num) h4 mem_C116
    exact h5.2
  rw [Nat.add_eq, Nat.cast_add, add_div]
  have hmain' : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) ≤ (mainI.2 : ℝ) / D := by
    rw [le_div_iff₀ hD]; exact hmain
  linarith
set_option maxHeartbeats 2000000 in
theorem blockD_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    (hJ : 0 < (blockVal true cells S1 S2 mc m2).2.1) :
    ((blockVal true cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  have hs : 0 ≤ s := hsp.le
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, hs1⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1) HALF
  have e : (blockVal true cells S1 S2 mc m2).2.1 = Nat.sub mainI.1 (corrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Dbf_div m hm s hsp]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      dsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have hM1 : D ≤ (Nat.mul mc D, Nat.mul m2 D).1 := by
      show D ≤ Nat.mul mc D
      rw [Nat.mul_eq]; exact Nat.le_mul_of_pos_left D (by omega)
    have hiM2 : Mem ((1 / (m : ℝ)) ^ 2) (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) :=
      mem_sq (div_pos one_pos hmR).le hiM
    have h := cellU_df (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      hsp hκ0 hκ1 hmR hS hK hM hM1 hiM hH hg0 hs1 hiM2
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (dsum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr : 2 * (((abel true cells (cells.map Fc)).1 : ℝ) / m + (((abel true cells (cells.map Fc)).2.1 : ℝ) -
      (abel true cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel true cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * max (1 - g0f m s) 0 * (1 / 2)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h4 := mem_mul (by linarith) (le_max_right _ _) h1 hom
    have h5 := mem_mul (mul_nonneg (by linarith) (le_max_right _ _)) (by norm_num) h4 mem_HALF
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
set_option maxHeartbeats 2000000 in
theorem blockJ2_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    :
    J2f m s ≤ ((blockVal true cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.2
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)) C116
  have e : (blockVal true cells S1 S2 mc m2).2.2.2 = Nat.add mainI.2 (halfCorrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.add mainI.2 (halfCorrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.2))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e]
  have hY0m : Mem ((m : ℝ) * (1 / 2) * g0f m s)
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1) := by
    have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
    exact mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hJ2 : J2f m s = (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) + (∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
    unfold J2f ysum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · first | (field_simp; ring) | field_simp | ring
    · apply Finset.sum_congr rfl; intro k _; first | (field_simp; ring) | field_simp | ring
  rw [hJ2]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ysum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_yf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH hY0m hg00
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (ysum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr := halfCorrUp_ge (abel true cells (cells.map Fc)).1 (abel true cells (cells.map Fc)).2.1 (abel true cells (cells.map Fc)).2.2
    mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := halfCorrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : S / (m : ℝ) ^ 2 ≤ (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hab (by positivity)
    have h2 : (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hmain : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) * D ≤ (mainI.2 : ℝ) := by
    have h1 := mem_add mem_ONE hiM
    have h3 := mem_mul hg00 hg00 hg0 hg0
    have h4 := mem_mul (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00) h1 h3
    have h5 := mem_mul (mul_nonneg (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00)) (by norm_num) h4 mem_C116
    exact h5.2
  rw [Nat.add_eq, Nat.cast_add, add_div]
  have hmain' : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) ≤ (mainI.2 : ℝ) / D := by
    rw [le_div_iff₀ hD]; exact hmain
  linarith
set_option maxHeartbeats 2000000 in
lemma s1f_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : s1f s ≤ s1f s' := by
  unfold s1f; exact Real.sqrt_le_sqrt (by nlinarith)
set_option maxHeartbeats 2000000 in
lemma skf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : skf s κ ≤ skf s' κ := by
  unfold skf; apply Real.sqrt_le_sqrt
  have : s ^ 2 ≤ s' ^ 2 := by nlinarith
  nlinarith [sq_nonneg κ]
set_option maxHeartbeats 2000000 in
lemma cross_sk {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : s * skf s' κ ≤ s' * skf s κ := by
  have hs' : 0 ≤ s' := le_trans hs h
  have hsk := skf_pos s κ; have hsk' := skf_pos s' κ
  have e1 : skf s κ ^ 2 = 1 + s ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have e2 : skf s' κ ^ 2 = 1 + s' ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have hss : s ^ 2 ≤ s' ^ 2 := by nlinarith
  have hsq : (s * skf s' κ) ^ 2 ≤ (s' * skf s κ) ^ 2 := by
    rw [mul_pow, mul_pow, e1, e2]
    nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg s) (sq_nonneg κ)]
  nlinarith [hsq, mul_nonneg hs hsk'.le, mul_nonneg hs' hsk.le]
set_option maxHeartbeats 2000000 in
lemma iRf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : iRf s κ ≤ iRf s' κ := by
  unfold iRf
  rw [div_le_div_iff₀ (skf_pos s κ) (skf_pos s' κ)]
  exact cross_sk κ hs h
set_option maxHeartbeats 2000000 in
lemma nf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') (hκ : κ ^ 2 ≤ 1) : nf s κ ≤ nf s' κ := by
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ; have h3 := s1f_pos s'; have h4 := skf_pos s' κ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have c1 : s * s1f s' ≤ s' * s1f s := by
    have := cross_sk 1 hs h
    unfold skf at this; unfold s1f; simpa using this
  have c2 := cross_sk κ hs h
  have hk : 0 ≤ 1 - κ ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left c1 hk, mul_le_mul_of_nonneg_left c2 hk]
set_option maxHeartbeats 2000000 in
lemma ef_mono (m : ℝ) (hm : 0 < m) {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : ef m s κ ≤ ef m s' κ := by
  unfold ef
  have := iRf_mono κ hs h
  have hm1 : 0 ≤ 1 / m := (div_pos one_pos hm).le
  nlinarith
set_option maxHeartbeats 2000000 in
lemma Vnf_anti (m : ℝ) {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') (hκ : κ ^ 2 ≤ 1) : Vnf m s' κ ≤ Vnf m s κ := by
  unfold Vnf
  have h1 := s1f_mono hs h; have h2 := skf_mono κ hs h
  have p1 := s1f_pos s; have p2 := skf_pos s κ
  have hk : 0 ≤ 1 - κ ^ 2 := by linarith
  have hden : 4 * ((s1f s + skf s κ) * skf s κ) ≤ 4 * ((s1f s' + skf s' κ) * skf s' κ) := by
    have := mul_le_mul (add_le_add h1 h2) h2 p2.le (by linarith [s1f_pos s', skf_pos s' κ])
    linarith
  have := div_le_div_of_nonneg_left hk (by positivity) hden
  linarith
set_option maxHeartbeats 2000000 in
lemma Ytf_ge (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : m / 2 * nf s κ ≤ Ytf m s κ := by
  unfold Ytf
  have hn := nf_nonneg s κ hs hκ
  have hi : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  nlinarith
def ptNl (S1 S2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (idiv (imul (S1, S2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))))
    (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))).1
def ptEh (S1 S2 m1 m2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul C008 (imul (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
    (iinv (Nat.mul m1 D, Nat.mul m2 D)))).2
set_option maxHeartbeats 2000000 in
lemma ptLists_eq (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 : ℕ) :
    ptLists cells S1 S2 mc m1 m2 = cells.map (fun c => (ptVv S1 S2 mc m2 c, ptNl S1 S2 c, ptEh S1 S2 m1 m2 c)) := rfl
set_option maxHeartbeats 2000000 in
lemma lo_sub_max {x y : ℝ} {a b : I} (hx : Lo x a) (hy : Up y b) : Lo (max 0 (x - y)) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.2 a.1 with h | h
  · rw [Nat.cast_sub h]
    have : ((a.1 : ℝ) - b.2) ≤ (x - y) * D := by rw [sub_mul]; linarith
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (le_max_left _ _) hD.le
set_option maxHeartbeats 2000000 in
lemma ptNl_lo {S1 S2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) : Lo (nf s κ) (idiv (imul (S1, S2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))))
      (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))) := by
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))) := mem_sub' hκ2 mem_ONE hk2
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul (S1, S2) (S1, S2)))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hs2)
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hlo : 0 < (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))).1 :=
    lt_of_lt_of_le D_posN (le_trans (D_le_isq_one_add _) (Nat.le_add_right _ _))
  have h := mem_div (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)) hlo (mem_mul hs (by linarith) hS hom) (mem_add hs1 hsk)
  exact lo_of_mem h
set_option maxHeartbeats 2000000 in
lemma ptEh_up {S1 S2 m1 m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    Up (ef m s κ) (imul C008 (imul (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
      (iinv (Nat.mul m1 D, Nat.mul m2 D)))) := by
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hsklo : 0 < (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))).1 :=
    lt_of_lt_of_le D_posN (D_le_isq_one_add _)
  have hiR : Mem (iRf s κ) (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))) :=
    mem_div hs (skf_pos s κ) hsklo hS hsk
  have hiM : Mem (1 / m) (iinv (Nat.mul m1 D, Nat.mul m2 D)) := mem_inv hm hMlo hM
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs (skf_pos s κ).le
  unfold ef
  exact up_of_mem (mem_mul (by norm_num) (mul_nonneg hiR0 (div_pos one_pos hm).le) mem_C008 (mem_mul hiR0 (div_pos one_pos hm).le hiR hiM))
def sbU (tap taq mcr : ℕ) (x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ :=
  (imul (x.1.1, x.1.1) (expnegUp (imul (cq tap taq) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1))
      (x.2.2.2, x.2.2.2))).1, expnegUp (imul (cq tap taq) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1))
      (x.2.2.2, x.2.2.2))).1)).2
set_option maxHeartbeats 2000000 in
lemma sbExp_eq (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (L0 Lb : List (ℕ × ℕ × ℕ)) (tap taq mcr : ℕ) :
    sbExp ex cells L0 Lb tap taq mcr = Nat.add (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).1
      (cdiv (Nat.sub (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).2.1 (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).2.2) mcr) := rfl
set_option maxHeartbeats 2000000 in
lemma lo_half (mcr : ℕ) : Lo ((mcr : ℝ) / 2) (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) := by
  show ((Nat.div (Nat.mul mcr D) 2 : ℕ) : ℝ) ≤ (mcr : ℝ) / 2 * D
  rw [Nat.mul_eq]
  calc ((Nat.div (mcr * D) 2 : ℕ) : ℝ) ≤ ((mcr * D : ℕ) : ℝ) / 2 := by
        have := (Nat.cast_div_le : (((mcr * D) / 2 : ℕ) : ℝ) ≤ ((mcr * D : ℕ) : ℝ) / ((2 : ℕ) : ℝ)); push_cast at this ⊢; exact this
    _ = (mcr : ℝ) / 2 * D := by push_cast; ring
set_option maxHeartbeats 2000000 in
lemma sbU_ge {tap taq mcr : ℕ} {x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} {v n e : ℝ} (htaq : 0 < taq) (hv0 : 0 ≤ v) (hn0 : 0 ≤ n)
    (hv0' : v * D ≤ (x.1.1 : ℝ)) (hn0' : (x.1.2.1 : ℝ) ≤ n * D) (he0' : e * D ≤ (x.2.2.2 : ℝ)) :
    v * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e))) * D ≤ (sbU tap taq mcr x : ℝ) := by
  have hv : Up v (x.1.1, x.1.1) := hv0'
  have hn : Lo n (x.1.2.1, x.1.2.1) := hn0'
  have he : Up e (x.2.2.2, x.2.2.2) := he0'
  have hlo : Lo (max 0 ((mcr : ℝ) / 2 * n - e)) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1)) (x.2.2.2, x.2.2.2)) :=
    lo_sub_max (lo_mul (by positivity) hn0 (lo_half mcr) hn) he
  have hT : Lo ((tap : ℝ) / taq) (cq tap taq) := lo_of_mem (mem_cq tap taq htaq)
  have hE := expnegUp_ub _ ((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e)) (lo_mul (by positivity) (le_max_left _ _) hT hlo)
  have h := up_mul hv0 (Real.exp_pos _).le hv hE
  exact h
set_option maxHeartbeats 2000000 in
theorem Ksf_ge_JI (m : ℕ) (hm : 0 < m) (s τ : ℝ) (hs : 0 < s) (hτ : 0 ≤ τ) :
    (τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s)))) / 2 * Dbf m s ≤ Ksf m s τ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg := g0f_pos m s hmR hs
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hY0p : 0 < Y0 := by rw [hY0]; positivity
  have h1 := chi_tangent τ ((m : ℝ) / 2) Y0
  set c' : ℝ := (τ - τ * Real.exp (-(τ * Y0))) / 2 with hc'
  have hc'0 : 0 ≤ c' := by
    rw [hc']
    have : Real.exp (-(τ * Y0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m)) ≤
      ((m : ℝ) + 1 - k) * (c' * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0))) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    have he0 := ef_nonneg m s ((k : ℝ) / m) hmR hs.le
    apply mul_le_mul_of_nonneg_left _ hk0
    have hr := chid_ratio τ Y0 (ef m s ((k : ℝ) / m)) hτ hY0p he0
    have hr' : 1 - Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m)))) ≤
        (1 + ef m s ((k : ℝ) / m) / Y0) * (1 - Real.exp (-(τ * Y0))) := by
      have e : (1 + ef m s ((k : ℝ) / m) / Y0) = (Y0 + ef m s ((k : ℝ) / m)) / Y0 := by field_simp
      rw [e, div_mul_eq_mul_div, le_div_iff₀ hY0p]
      linarith
    have := mul_le_mul_of_nonneg_left hr' (mul_nonneg (mul_nonneg hτ (by norm_num : (0 : ℝ) ≤ 1 / 2)) he0)
    rw [hc']
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  unfold Ksf Dbf
  rw [← hY0]
  have eb : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m)) =
      ((m : ℝ) + 1 - k) * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0)) := by
    intro k _
    unfold eoBf
    rw [← hY0]; ring
  rw [Finset.sum_congr rfl eb]
  set SR : ℝ := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0)) with hSR
  have hSR' : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (c' * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0))) = c' * SR := by
    rw [hSR, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hSR'] at hsum
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hN
  have e3 : (m : ℝ) * (1 / 2) * g0f m s = Y0 := hY0.symm
  nlinarith [h2, hsum]
set_option maxHeartbeats 2000000 in
theorem Pa_real {p q m2 sa Jl : ℕ} (hq : 0 < q) (hok : p * p * m2 * sa < 6 * (q * q) * Jl)
    {τ m S I : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 < m) (hm : m ≤ m2)
    (hS : S ≤ m ^ 4 * sa / D) (hI : τ * (m ^ 3 * Jl / D) ≤ I) :
    τ ^ 2 / 6 * S < I / τ := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hokR : (p : ℝ) * p * m2 * sa < 6 * ((q : ℝ) * q) * Jl := by exact_mod_cast hok
  have hsa : (0 : ℝ) ≤ sa := Nat.cast_nonneg _
  have h1 : τ ^ 2 * m * sa ≤ ((p : ℝ) / q) ^ 2 * m2 * sa := by
    apply mul_le_mul_of_nonneg_right _ hsa
    exact mul_le_mul (pow_le_pow_left₀ hτ0.le hτ 2) hm hm0.le (sq_nonneg _)
  have h2 : ((p : ℝ) / q) ^ 2 * m2 * sa < 6 * Jl := by
    have e : ((p : ℝ) / q) ^ 2 * m2 * sa = (p : ℝ) * p * m2 * sa / ((q : ℝ) * q) := by field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  have hIt : m ^ 3 * Jl / D ≤ I / τ := by rw [le_div_iff₀ hτ0]; linarith
  have h3 : τ ^ 2 / 6 * S ≤ τ ^ 2 / 6 * (m ^ 4 * sa / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h4 : τ ^ 2 / 6 * (m ^ 4 * sa / D) < m ^ 3 * Jl / D := by
    have e : τ ^ 2 / 6 * (m ^ 4 * sa / D) = m ^ 3 * (τ ^ 2 * m * sa) / (6 * D) := by ring
    rw [e, div_lt_div_iff₀ (by positivity) hD]
    have hm3 : 0 < m ^ 3 := by positivity
    have := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hm3
    nlinarith
  linarith
set_option maxHeartbeats 2000000 in
lemma F_le_fJ (p q m2 : ℕ) (hq : 0 < q) (hp : 0 < p) (hm2 : 0 < m2) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ (p : ℝ) * m2 / (2 * q)) :
    (if Nat.blt (Nat.mul 2 q) (Nat.mul p m2) then
        ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) / ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ)
      else ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) / ((Nat.mul 12 q : ℕ) : ℝ)) ≤ fJ x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m2 := by exact_mod_cast hm2
  set x0 : ℝ := (p : ℝ) * m2 / (2 * q) with hx0def
  have hx0p : 0 < x0 := by rw [hx0def]; positivity
  have hmono : fJ x0 ≤ fJ x := fJ_antitone (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr hx0p) hx
  split
  · rename_i h
    have hlt : 2 * q < p * m2 := by simpa [Nat.blt_eq, Nat.mul_eq] using h
    have hsub : ((Nat.sub (Nat.mul p m2) (Nat.mul 2 q) : ℕ) : ℝ) = (p : ℝ) * m2 - 2 * q := by
      rw [Nat.sub_eq, Nat.mul_eq, Nat.mul_eq, Nat.cast_sub hlt.le]; push_cast; ring
    have e : ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) / ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ) =
        (x0 - 1) / x0 ^ 2 := by
      rw [show ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) = (2 * q) * ((p : ℝ) * m2 - 2 * q) by
            rw [Nat.mul_eq, Nat.cast_mul, hsub, Nat.mul_eq]; push_cast; ring,
          show ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ) = ((p : ℝ) * m2) * ((p : ℝ) * m2) by
            simp only [Nat.mul_eq]; push_cast; ring, hx0def]
      first | (field_simp; ring) | field_simp
    rw [e]
    exact le_trans (fJ_ge1 x0 hx0p) hmono
  · rename_i h
    have hle : p * m2 ≤ 2 * q := by
      have : ¬ (2 * q < p * m2) := by simpa [Nat.blt_eq, Nat.mul_eq] using h
      omega
    have hsub : ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) = 6 * q - (p : ℝ) * m2 := by
      rw [Nat.sub_eq, Nat.mul_eq, Nat.mul_eq, Nat.cast_sub (by omega)]; push_cast; ring
    have e : ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) / ((Nat.mul 12 q : ℕ) : ℝ) = 1 / 2 - x0 / 6 := by
      rw [hsub, show ((Nat.mul 12 q : ℕ) : ℝ) = 12 * q by rw [Nat.mul_eq]; push_cast; ring, hx0def]
      first | (field_simp; ring) | field_simp
    rw [e]
    exact le_trans (fJ_ge2 x0 hx0p) hmono
set_option maxHeartbeats 2000000 in
theorem Pb_of_okII {p q m2 Sb J2c Fn Fd : ℕ} (hq : 0 < q) (hFd : 0 < Fd)
    (hok : 8 * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn)
    (m : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (s τ : ℝ) (hs : 0 ≤ s) (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q)
    (hJ2 : J2f m s ≤ (J2c : ℝ) / D) (hF : (Fn : ℝ) / Fd ≤ fJ (τ * m / 2)) {S : ℝ} (hS : S ≤ (m : ℝ) ^ 4 * Sb / D) :
    τ ^ 4 / 24 * S < Ksf m s τ := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have h1 := okII_real hq hFd hok hτ0.le hτ hmR hmm' hF
  have hK := Ksf_ge_JII m hm s τ hs hτ0
  have hτm : 0 < τ ^ 2 * (m : ℝ) ^ 3 := by positivity
  have h2 : τ ^ 2 * (m : ℝ) ^ 3 * (τ ^ 2 * m * Sb / (24 * D)) < τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * fJ (τ * m / 2) / 8 - J2f m s) := by
    apply mul_lt_mul_of_pos_left _ hτm
    linarith
  have h3 : τ ^ 4 / 24 * S ≤ τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have e : τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) = τ ^ 2 * (m : ℝ) ^ 3 * (τ ^ 2 * m * Sb / (24 * D)) := by ring
  linarith
set_option maxHeartbeats 2000000 in
theorem Pb_of_okI {p q m2 Sb Dn eb B : ℕ} (hq : 0 < q) (hp : 0 < p) (hDn : 0 < Dn)
    (hok : 2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - eb) * Dn)) (heb : eb < D)
    (hebE : (D : ℝ) * Real.exp (-((p : ℝ) / q * ((B : ℝ) / D))) ≤ eb)
    (m : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (s τ : ℝ) (hs : 0 < s) (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q)
    (hB : (B : ℝ) / D ≤ (m : ℝ) * (1 / 2) * g0f m s) (hDb : (Dn : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2)
    {S : ℝ} (hS : S ≤ (m : ℝ) ^ 4 * Sb / D) :
    τ ^ 4 / 24 * S < Ksf m s τ := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have htb : (0 : ℝ) < (p : ℝ) / q := by positivity
  have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  set B' : ℝ := (B : ℝ) / D with hB'
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  set E : ℝ := Real.exp (-((p : ℝ) / q * B')) with hE
  have h1 := okI_real hq hp hDn hok heb hτ0.le hτ hmR.le hmm' hebE
  have hE1 : E < 1 := by
    have : (D : ℝ) * E < D := lt_of_le_of_lt hebE (by exact_mod_cast heb)
    nlinarith
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hK := Ksf_ge_JI m hm s τ hs hτ0.le
  rw [← hY0] at hK
  have hexpY : Real.exp (-(τ * Y0)) ≤ Real.exp (-(τ * B')) := Real.exp_le_exp.mpr (by nlinarith)
  have hanti := omexp_div_antitone B' hB'0 (Set.mem_Ioi.mpr hτ0) (Set.mem_Ioi.mpr htb) hτ
  simp only at hanti
  have hc : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) ≤ (τ - τ * Real.exp (-(τ * Y0))) / 2 := by
    have a1 : (1 - E) / ((p : ℝ) / q) ≤ (1 - Real.exp (-(τ * B'))) / τ := by rw [hE]; exact hanti
    have a2 : τ * ((1 - E) / ((p : ℝ) / q)) ≤ 1 - Real.exp (-(τ * B')) := by
      have := (le_div_iff₀ hτ0).mp a1
      linarith
    have e1 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) = τ * (τ * ((1 - E) / ((p : ℝ) / q))) / 2 := by
      first | (field_simp; ring) | field_simp | ring
    rw [e1]
    have a3 : τ * (τ * ((1 - E) / ((p : ℝ) / q))) ≤ τ * (1 - Real.exp (-(τ * Y0))) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ0.le
    linarith
  have hDb' : (m : ℝ) ^ 2 * ((Dn : ℝ) / D) ≤ Dbf m s := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).mp hDb
    linarith
  have hDn0 : (0 : ℝ) < (Dn : ℝ) / D := by have : (0 : ℝ) < Dn := (by exact_mod_cast hDn); positivity
  have hcoef : 0 ≤ τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) := by
    have : 0 < 1 - E := by linarith
    positivity
  have hK2 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) * ((m : ℝ) ^ 2 * ((Dn : ℝ) / D)) ≤ Ksf m s τ := by
    have c1 := mul_le_mul hc hDb' (by positivity) (le_trans hcoef hc)
    linarith
  have h3 : τ ^ 4 / 24 * S ≤ τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have e2 : τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) = τ ^ 2 * (m : ℝ) ^ 2 * (τ ^ 2 * (m : ℝ) ^ 2 * Sb / (24 * D)) := by ring
  have e3 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) * ((m : ℝ) ^ 2 * ((Dn : ℝ) / D)) =
      τ ^ 2 * (m : ℝ) ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q)) * Dn / D) := by ring
  have h4 : τ ^ 2 * (m : ℝ) ^ 2 * (τ ^ 2 * (m : ℝ) ^ 2 * Sb / (24 * D)) < τ ^ 2 * (m : ℝ) ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q)) * Dn / D) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  linarith
set_option maxHeartbeats 2000000 in
theorem dd_H4 (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (htq : 0 < tq) (hg : gridOK1 m2 cells = true) (hdd : ddOK false cells S1 S2 mc m2 tp tq = true)
    (b : ℝ) (hb : 0 < b) (hS : Mem (Real.sinh (b / 2)) (S1, S2)) (τ : ℝ) (hτ : (tp : ℝ) / tq ≤ τ) :
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Yh m k b + eh m k b)) + 2 <
      ((m : ℝ) + 1) * Real.cosh (τ * ((m : ℝ) / 2)) := by
  have hm : 0 < m := by omega
  have hs : 0 ≤ Real.sinh (b / 2) := (sinh_half_pos b hb).le
  have e : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Yh m k b + eh m k b)) =
      ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m (Real.sinh (b / 2)) ((k : ℝ) / m) + ef m (Real.sinh (b / 2)) ((k : ℝ) / m))) := by
    intro k _
    rw [Yh_eq m k hm b hb, eh_eq m k hm b hb]
  rw [Finset.sum_congr rfl e]
  exact dd_sound cells S1 S2 mc m2 tp tq m hmc hlo hhi htq hg hdd (Real.sinh (b / 2)) hs hS τ hτ
set_option maxHeartbeats 2000000 in
theorem abel_col (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (f : ℝ → ℝ) (m2 mcr m : ℕ)
    (hm : 0 < m) (hhi : m ≤ m2) (hmcr : 1 ≤ mcr) (hmcrm : mcr ≤ m)
    (hg : (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true))
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((U c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      (m : ℝ) * ((Nat.add (abel ex cells (cells.map U)).1
        (cdiv (Nat.sub (abel ex cells (cells.map U)).2.1 (abel ex cells (cells.map U)).2.2) mcr) : ℕ) : ℝ) / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev ex cells (cells.map U)).2.1 / D + (abelRev ex cells (cells.map U)).2.2.1 -
        (abelRev ex cells (cells.map U)).2.2.2) / D := by
    rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
    · subst hex
      have hgs : gstep m2 cells 0 0 0 = true := by
        unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
      have hhead0 : (cells.headD zD).1 = 0 := by
        unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
      have hOK := gstep_sound m m2 hm hhi f U cells 0 0 0 hgs hcell
      have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
      rw [hG0] at hOK
      have h := abel_sound m hm f cells (cells.map U) 0 hOK
      rw [hhead0] at h
      have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
        apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
      have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
        unfold cntF
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_false_of_mem
        intro k _; push_cast; push_neg; positivity
      rw [hall, hc0] at h
      simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at h
      exact h
    · subst hex
      exact abel_exact_generic m hm f U cells hg hcell
  have hP := abel_fst_ge_any ex cells (cells.map U)
  rw [abel_snd_any, abel_thd_any]
  set A : ℕ := (abelRev ex cells (cells.map U)).2.1 with hA
  set Qp : ℕ := (abelRev ex cells (cells.map U)).2.2.1 with hQp
  set Qn : ℕ := (abelRev ex cells (cells.map U)).2.2.2 with hQn
  set P : ℕ := (abel ex cells (cells.map U)).1 with hPdef
  rw [Nat.add_eq, Nat.sub_eq, Nat.cast_add]
  have hc : ((Qp : ℝ) - Qn) / m ≤ (cdiv (Qp - Qn) mcr : ℝ) := by
    rcases le_total Qn Qp with hq | hq
    · have h1 := le_cdiv (Qp - Qn) mcr (by omega)
      have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
      rw [hQ] at h1
      have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
      have h2 : ((Qp : ℝ) - Qn) / m ≤ ((Qp : ℝ) - Qn) / mcr :=
        div_le_div_of_nonneg_left hQ0 (by exact_mod_cast (show 0 < mcr by omega)) (by exact_mod_cast hmcrm)
      linarith
    · have : ((Qp : ℝ) - Qn) / m ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by have : (Qp : ℝ) ≤ Qn := (by exact_mod_cast hq); linarith) hmR.le
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cdiv (Qp - Qn) mcr : ℝ))]
  have key : (m : ℝ) * A / D + Qp - Qn ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mcr : ℝ)) := by
    have h1 : (m : ℝ) * A / D ≤ (m : ℝ) * P := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hP hmR.le
    have h2 : ((Qp : ℝ) - Qn) ≤ (m : ℝ) * (cdiv (Qp - Qn) mcr : ℝ) := by
      rw [div_le_iff₀ hmR] at hc; linarith
    nlinarith
  calc ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤ ((m : ℝ) * A / D + Qp - Qn) / D := hab
    _ ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mcr : ℝ)) / D := div_le_div_of_nonneg_right key hD.le
noncomputable def sbfR (m s sb : ℝ) (tap taq mcr : ℕ) (κ : ℝ) : ℝ :=
  vsum m s κ * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s κ - ef m sb κ)))
def sbF (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  sbU tap taq mcr ((ptVv S1 S2 mc m2 c, ptNl S1 S2 c, ptEh S1 S2 m1 m2 c), (ptVv Sb1 Sb2 mcb m2 c, ptNl Sb1 Sb2 c, ptEh Sb1 Sb2 m1 m2 c))
set_option maxHeartbeats 2000000 in
lemma zip_map_map {α β γ : Type} (f g : α → β) (h : β × β → γ) (l : List α) :
    ((l.map f).zip (l.map g)).map h = l.map (fun a => h (f a, g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
set_option maxHeartbeats 2000000 in
lemma sbExp_eq2 (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ) :
    sbExp ex cells (ptLists cells S1 S2 mc m1 m2) (ptLists cells Sb1 Sb2 mcb m1 m2) tap taq mcr =
      Nat.add (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).1
        (cdiv (Nat.sub (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).2.1
          (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).2.2) mcr) := by
  have h : ((ptLists cells S1 S2 mc m1 m2).zip (ptLists cells Sb1 Sb2 mcb m1 m2)).map (sbU tap taq mcr) =
      cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr) := by
    rw [ptLists_eq, ptLists_eq, zip_map_map]
    rfl
  rw [sbExp_eq, h]
set_option maxHeartbeats 2000000 in
lemma sbU_ge3 {tap taq mcr V0 N0 X1 X2 X3 Eb : ℕ} {v n e : ℝ} (htaq : 0 < taq) (hv0 : 0 ≤ v) (hn0 : 0 ≤ n)
    (hv : v * D ≤ (V0 : ℝ)) (hn : (N0 : ℝ) ≤ n * D) (he : e * D ≤ (Eb : ℝ)) :
    v * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e))) * D ≤ (sbU tap taq mcr ((V0, N0, X1), (X2, X3, Eb)) : ℝ) :=
  sbU_ge (x := ((V0, N0, X1), (X2, X3, Eb))) htaq hv0 hn0 hv hn he
set_option maxHeartbeats 2000000 in
lemma ptNl_le {S1 S2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) : ((ptNl S1 S2 c : ℕ) : ℝ) ≤ nf s κ * D := by
  unfold ptNl
  exact ptNl_lo hs hκ0 hκ1 hS hK
set_option maxHeartbeats 2000000 in
lemma ptEh_le {S1 S2 m1 m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    ef m s κ * D ≤ ((ptEh S1 S2 m1 m2 c : ℕ) : ℝ) := by
  unfold ptEh
  exact ptEh_up hs hκ0 hm hS hK hM hMlo
set_option maxHeartbeats 2000000 in
lemma sbF_cell {S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s sb κ m : ℝ} (htaq : 0 < taq)
    (hs : 0 ≤ s) (hsb : 0 ≤ sb) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hSb : Mem sb (Sb1, Sb2)) (hK : Mem κ (c.1, c.2.1))
    (hM : Mem m (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1)
    (hMa : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMalo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    sbfR m s sb tap taq mcr κ * D ≤ ((sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr c : ℕ) : ℝ) := by
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hv := ptVv_ge (c := c) hs hκ0 hκ1 hm hS hK hM hMlo
  have hn := ptNl_le (c := c) hs hκ0 hκ1 hS hK
  have he := ptEh_le (c := c) (m1 := m1) (m2 := m2) hsb hκ0 hm hSb hK hMa hMalo
  have hv0 : 0 ≤ vsum m s κ := by
    unfold vsum
    have h1 := Vnf_nonneg m s κ hm hκ2
    have h2 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
    positivity
  unfold sbF sbfR
  exact sbU_ge3 htaq hv0 (nf_nonneg s κ hs hκ2) hv hn he
set_option maxHeartbeats 2000000 in
theorem sbExp_sound (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr m : ℕ) (hmc : 1 ≤ mc)
    (hlo : mc ≤ m) (hhi : m ≤ m2) (hm1 : 1 ≤ m1) (hm1m : m1 ≤ m) (hmcr : 1 ≤ mcr) (hmcrm : mcr ≤ m) (htaq : 0 < taq)
    (s sb : ℝ) (hs : 0 ≤ s) (hsb : 0 ≤ sb) (hS : Mem s (S1, S2)) (hSb : Mem sb (Sb1, Sb2))
    (hg : (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true)) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 *
        Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s ((k : ℝ) / m) - ef m sb ((k : ℝ) / m)))) ≤
      (m : ℝ) ^ 4 * (sbExp ex cells (ptLists cells S1 S2 mc m1 m2) (ptLists cells Sb1 Sb2 mcb m1 m2) tap taq mcr : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hMa : Mem (m : ℝ) (Nat.mul m1 D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul m1 D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1m) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMalo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul m1 D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      sbfR m s sb tap taq mcr ((k : ℝ) / m) ≤ ((sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    rw [le_div_iff₀ hD]
    exact sbF_cell htaq hs hsb hκ0 hκ1 hmR hS hSb ⟨h1, h2⟩ hM hMlo hMa hMalo
  have hab := abel_col ex cells (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr) (sbfR m s sb tap taq mcr) m2 mcr m hm hhi hmcr hmcrm hg hcell
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 *
        Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s ((k : ℝ) / m) - ef m sb ((k : ℝ) / m)))) =
      (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, sbfR m s sb tap taq mcr ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold sbfR vsum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    first | (field_simp; ring) | field_simp | ring
  rw [hsum, sbExp_eq2]
  have e : ∀ X : ℝ, (m : ℝ) ^ 3 * ((m : ℝ) * X / D) = (m : ℝ) ^ 4 * X / D := fun X => by ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left hab (by positivity)
set_option maxHeartbeats 2000000 in
lemma allR_true {f : ℕ → Bool} : ∀ {n : ℕ}, allR f n = true → ∀ k, k < n → f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : (allR f n && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
    · exact allR_true h'.1 k hk'
    · rw [hk']; exact h'.2
set_option maxHeartbeats 2000000 in
lemma getD_mem {α : Type} (d : α) : ∀ (l : List α) (i : ℕ), i < l.length → l.getD i d ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: r, 0, _ => by simp
  | x :: r, i + 1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem x (getD_mem d r i (by simp at h; omega))
set_option maxHeartbeats 2000000 in
lemma headD_eq_getD {α : Type} (d : α) : ∀ (l : List α), l.headD d = l.getD 0 d
  | [] => by simp
  | _ :: _ => by simp
set_option maxHeartbeats 2000000 in
lemma getLastD_eq_getD {α : Type} (d : α) (l : List α) : l.getLastD d = l.getD (l.length - 1) d := by
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
set_option maxHeartbeats 2000000 in
lemma zip_tail_getD {α : Type} (d : α) (P : α → α → Bool) : ∀ (l : List α), (l.zip l.tail).all (fun p => P p.1 p.2) = true →
    ∀ i, i + 1 < l.length → P (l.getD i d) (l.getD (i + 1) d) = true
  | [], _, i, h => absurd h (by simp)
  | [_], _, i, h => absurd h (by simp)
  | x :: y :: r, h, 0, _ => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simpa using h.1
  | x :: y :: r, h, i + 1, hi => by
    have h' : ((y :: r).zip (y :: r).tail).all (fun p => P p.1 p.2) = true := by
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢
      exact h.2
    have := zip_tail_getD d P (y :: r) h' i (by simp at hi ⊢; omega)
    simpa only [List.getD_cons_succ] using this
noncomputable def uv (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ := (x.1 : ℝ) / x.2.1
set_option maxHeartbeats 2000000 in
lemma ug_step {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ugOK x y = true) (hx : 0 < x.2.1) (hy : 0 < y.2.1) :
    uv x < uv y ∧ x.2.2.2.2 ≤ y.2.2.2.2 := by
  unfold ugOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq] at h
  refine ⟨?_, h.2⟩
  unfold uv
  have hx' : (0 : ℝ) < x.2.1 := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y.2.1 := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hx' hy']
  exact_mod_cast h.1
set_option maxHeartbeats 2000000 in
lemma ug_mono (UG : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hpos : ∀ i, i < UG.length → 0 < (UG.getD i z5).2.1)
    (h : (UG.zip UG.tail).all (fun p => ugOK p.1 p.2) = true) (i : ℕ) :
    ∀ j, i ≤ j → j < UG.length → uv (UG.getD i z5) ≤ uv (UG.getD j z5) ∧ (UG.getD i z5).2.2.2.2 ≤ (UG.getD j z5).2.2.2.2 ∧
      (i < j → uv (UG.getD i z5) < uv (UG.getD j z5)) := by
  intro j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact ⟨le_refl _, le_refl _, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with e | hlt
    · rw [← e]; exact ⟨le_refl _, le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
    · have hij' : i ≤ j := by omega
      have ih' := ih hij' (by omega)
      have hs := ug_step (zip_tail_getD z5 ugOK UG h j hj) (hpos j (by omega)) (hpos (j + 1) hj)
      exact ⟨le_trans ih'.1 hs.1.le, le_trans ih'.2.1 hs.2, fun _ => lt_of_le_of_lt ih'.1 hs.1⟩
set_option maxHeartbeats 2000000 in
lemma ptOK_spec {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) :
    0 < x.2.1 ∧ m1 ≤ x.2.2.2.2 ∧ sinhK x.1 x.2.1 = (x.2.2.1, x.2.2.2.1) ∧
      (x.2.2.2.2 = m1 ∨ 2025 * (x.2.2.2.2 - 1) ^ 3 * D ^ 4 < 208 * x.2.2.1 ^ 4) := by
  unfold ptOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, beq_iff_eq, Nat.mul_eq, Nat.pow_eq,
    Nat.sub_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
set_option maxHeartbeats 2000000 in
lemma pt_mem {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) (hub : x.1 * D ≤ 2 ^ 141 * x.2.1) :
    Mem (Real.sinh (uv x / 2)) (x.2.2.1, x.2.2.2.1) := by
  have hs := ptOK_spec h
  have := sinhK_mem x.1 x.2.1 hs.1 hub
  rw [hs.2.2.1] at this
  unfold uv; exact this
set_option maxHeartbeats 2000000 in
lemma sinh_half_mono {u v : ℝ} (h : u ≤ v) : Real.sinh (u / 2) ≤ Real.sinh (v / 2) :=
  Real.sinh_le_sinh.mpr (by linarith)
set_option maxHeartbeats 2000000 in
lemma outer_quartic (m : ℕ) (hm : 0 < m) (σ : ℝ) (hσ : 0 < σ)
    (h : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / σ) : 208 * σ ^ 4 ≤ 2025 * (m : ℝ) ^ 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set x : ℝ := ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (mul_pos (by norm_num) hmR) _
  have hx4 : x ^ 4 = (13 / 25 : ℝ) * m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h0 := (le_div_iff₀ hσ).mp h
  have h1 : σ * x ≤ 3 / 2 * m := by
    have e : σ * x = 3 / 2 * (2 / 3 * x * σ) := by ring
    rw [e]; linarith
  have h2 : (σ * x) ^ 4 ≤ (3 / 2 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ (mul_pos hσ hx0).le h1 4
  have e1 : (σ * x) ^ 4 = (σ ^ 4 * (13 / 25)) * m := by rw [mul_pow, hx4]; ring
  have e2 : (3 / 2 * (m : ℝ)) ^ 4 = (81 / 16 * (m : ℝ) ^ 3) * m := by ring
  rw [e1, e2] at h2
  have h5 : σ ^ 4 * (13 / 25) ≤ 81 / 16 * (m : ℝ) ^ 3 := le_of_mul_le_mul_right h2 hmR
  linarith
set_option maxHeartbeats 2000000 in
lemma rel_core {M S1 : ℕ} {σ σb : ℝ} (m : ℕ) (hS : (S1 : ℝ) ≤ σ * D) (hσb : σ ≤ σb)
    (hq : 208 * σb ^ 4 ≤ 2025 * (m : ℝ) ^ 3) (hc : 2025 * M ^ 3 * D ^ 4 < 208 * S1 ^ 4) : M < m := by
  have hD := D_pos
  by_contra hcon
  push_neg at hcon
  have hcR : (2025 : ℝ) * (M : ℝ) ^ 3 * (D : ℝ) ^ 4 < 208 * (S1 : ℝ) ^ 4 := by exact_mod_cast hc
  have hS0 : (0 : ℝ) ≤ S1 := Nat.cast_nonneg _
  have hσ0 : 0 ≤ σ := by
    by_contra hneg; push_neg at hneg
    have : σ * D < 0 := mul_neg_of_neg_of_pos hneg hD
    linarith
  have h1 : (S1 : ℝ) ^ 4 ≤ (σ * D) ^ 4 := pow_le_pow_left₀ hS0 hS 4
  have h2 : σ ^ 4 ≤ σb ^ 4 := pow_le_pow_left₀ hσ0 hσb 4
  have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := pow_pos hD 4
  have h3 : (m : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcon) 3
  have h4 : 208 * (S1 : ℝ) ^ 4 ≤ 208 * σb ^ 4 * (D : ℝ) ^ 4 := by
    have e : (σ * D) ^ 4 = σ ^ 4 * (D : ℝ) ^ 4 := by ring
    have h4a : (σ * D) ^ 4 ≤ σb ^ 4 * (D : ℝ) ^ 4 := by rw [e]; exact mul_le_mul_of_nonneg_right h2 hD4.le
    linarith
  have h5 : 208 * σb ^ 4 * (D : ℝ) ^ 4 ≤ 2025 * (M : ℝ) ^ 3 * (D : ℝ) ^ 4 := by
    have : 208 * σb ^ 4 ≤ 2025 * (M : ℝ) ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right this hD4.le
  linarith
set_option maxHeartbeats 2000000 in
lemma pt_rel {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) (hub : x.1 * D ≤ 2 ^ 141 * x.2.1) (m : ℕ) (hm1 : m1 ≤ m)
    {b : ℝ} (hxb : uv x ≤ b) (hq : 208 * Real.sinh (b / 2) ^ 4 ≤ 2025 * (m : ℝ) ^ 3) : x.2.2.2.2 ≤ m := by
  have hs := ptOK_spec h
  rcases hs.2.2.2 with e | hc
  · rw [e]; exact hm1
  · have hM := pt_mem h hub
    have := rel_core m hM.1 (sinh_half_mono hxb) hq hc
    omega
set_option maxHeartbeats 2000000 in
lemma chainP_find (τ : ℝ) : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (pp pq tp tq : ℕ), 0 < pq → chainP L pp pq tp tq = true →
    (pp : ℝ) / pq < τ → τ ≤ (tp : ℝ) / tq →
    ∃ c ∈ L, 0 < c.2.1 ∧ 0 < c.2.2.2 ∧ (c.1 : ℝ) / c.2.1 ≤ τ ∧ τ ≤ (c.2.2.1 : ℝ) / c.2.2.2 := by
  intro L
  induction L with
  | nil =>
    intro pp pq tp tq hpq h h1 h2
    have e : pp * tq = tp * pq := by
      have h' : Nat.beq (Nat.mul pp tq) (Nat.mul tp pq) = true := h
      simpa [Nat.beq_eq, Nat.mul_eq] using h'
    exfalso
    by_cases htq : tq = 0
    · subst htq
      simp at h2
      have : (0 : ℝ) ≤ (pp : ℝ) / pq := by positivity
      linarith
    · have hpq' : (0 : ℝ) < pq := by exact_mod_cast hpq
      have htq' : (0 : ℝ) < tq := by exact_mod_cast (Nat.pos_of_ne_zero htq)
      have eR : (pp : ℝ) * tq = tp * pq := by exact_mod_cast e
      have : (pp : ℝ) / pq = (tp : ℝ) / tq := by rw [div_eq_div_iff hpq'.ne' htq'.ne']; linarith
      linarith
  | cons c r ih =>
    intro pp pq tp tq hpq h h1 h2
    have h' : (Nat.blt 0 c.2.1 && Nat.blt 0 c.2.2.2 && Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainP r c.2.2.1 c.2.2.2 tp tq) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.mul_eq] at h'
    obtain ⟨⟨⟨ha, hb⟩, he⟩, hr⟩ := h'
    by_cases hc : τ ≤ (c.2.2.1 : ℝ) / c.2.2.2
    · refine ⟨c, List.mem_cons_self .., ha, hb, ?_, hc⟩
      have hpq' : (0 : ℝ) < pq := by exact_mod_cast hpq
      have ha' : (0 : ℝ) < c.2.1 := by exact_mod_cast ha
      have eR : (c.1 : ℝ) * pq = pp * c.2.1 := by exact_mod_cast he
      have : (c.1 : ℝ) / c.2.1 = (pp : ℝ) / pq := by rw [div_eq_div_iff ha'.ne' hpq'.ne']; linarith
      rw [this]; exact h1.le
    · push_neg at hc
      obtain ⟨c', hc', rest⟩ := ih c.2.2.1 c.2.2.2 tp tq hb hr hc h2
      exact ⟨c', List.mem_cons_of_mem c hc', rest⟩
set_option maxHeartbeats 2000000 in
lemma lookSA_mem : ∀ (L : List (ℕ × ℕ)) (i : ℕ), hasSA L i = true → ∃ x ∈ L, x.1 = i ∧ lookSA L i = x.2
  | [], i, h => absurd h (by simp [hasSA])
  | x :: r, i, h => by
    by_cases hx : x.1 = i
    · refine ⟨x, List.mem_cons_self .., hx, ?_⟩
      have hb : Nat.beq x.1 i = true := by rw [Nat.beq_eq]; exact hx
      show (if Nat.beq x.1 i = true then x.2 else lookSA r i) = x.2
      rw [if_pos hb]
    · have hb : Nat.beq x.1 i = false := by
        cases hc : Nat.beq x.1 i
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) hx
      have h' : (Nat.beq x.1 i || hasSA r i) = true := h
      rw [hb, Bool.false_or] at h'
      obtain ⟨y, hy, e1, e2⟩ := lookSA_mem r i h'
      refine ⟨y, List.mem_cons_of_mem x hy, e1, ?_⟩
      show (if Nat.beq x.1 i = true then x.2 else lookSA r i) = y.2
      rw [if_neg (by rw [hb]; exact Bool.false_ne_true)]
      exact e2
set_option maxHeartbeats 2000000 in
lemma sa_entry (G : GD) (hp : Nat.ble G.SA.length (Nat.mul 8 G.np) = true) (hpts : allR (ptsOK G) G.np = true)
    (x : ℕ × ℕ) (hx : x ∈ G.SA) :
    saOf false G.gm ((ptLists G.gm (G.UG.getD x.1 z5).2.2.1 (G.UG.getD x.1 z5).2.2.2.1 (G.UG.getD x.1 z5).2.2.2.2 G.m1 G.m2).map
      (fun y => y.1)) (G.UG.getD x.1 z5).2.2.2.2 = x.2 := by
  obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hx
  have hlen : G.SA.length ≤ 8 * G.np := by simpa [Nat.ble_eq, Nat.mul_eq] using hp
  have hj : t / 8 < G.np := by omega
  have hb := allR_true hpts (t / 8) hj
  unfold ptsOK at hb
  rw [List.all_eq_true] at hb
  have hmem : x ∈ (G.SA.drop (Nat.mul 8 (t / 8))).take 8 := by
    rw [Nat.mul_eq]
    have h1 : t - 8 * (t / 8) < 8 := by omega
    have h2 : 8 * (t / 8) + (t - 8 * (t / 8)) = t := by omega
    have h3 : t - 8 * (t / 8) < ((G.SA.drop (8 * (t / 8))).take 8).length := by
      simp only [List.length_take, List.length_drop]; omega
    have e : ((G.SA.drop (8 * (t / 8))).take 8)[t - 8 * (t / 8)] = x := by
      rw [List.getElem_take, List.getElem_drop]
      simp only [h2]; exact hxt
    rw [← e]; exact List.getElem_mem h3
  have := hb x hmem
  simpa [beq_iff_eq] using this
set_option maxHeartbeats 2000000 in
lemma bcOK_spec (G : GD) (hbc : bcOK G = true) :
    0 < G.BC.length ∧ (G.BC.getD 0 z7).1 = 0 ∧ (G.BC.getD (G.BC.length - 1) z7).2.1 = G.UG.length - 1 ∧
      (∀ r, r + 1 < G.BC.length → (G.BC.getD r z7).2.1 = (G.BC.getD (r + 1) z7).1) ∧
      (∀ r, r < G.BC.length → (G.BC.getD r z7).1 < (G.BC.getD r z7).2.1) := by
  unfold bcOK at hbc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.sub_eq] at hbc
  obtain ⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hcons⟩, hall⟩ := hbc
  rw [headD_eq_getD] at hhead
  rw [getLastD_eq_getD] at hlast
  refine ⟨hlen, hhead, hlast, ?_, ?_⟩
  · intro r hr
    have hstep := zip_tail_getD z7 (fun p q => Nat.beq p.2.1 q.1) G.BC hcons r hr
    simpa only [Nat.beq_eq] using hstep
  · intro r hr
    rw [List.all_eq_true] at hall
    have := hall _ (getD_mem z7 G.BC r hr)
    simpa only [Nat.blt_eq] using this
set_option maxHeartbeats 2000000 in
lemma block_find (G : GD) (hbc : bcOK G = true) (b : ℝ) (hb0 : uv (G.UG.getD 0 z5) < b)
    (hbL : b ≤ uv (G.UG.getD (G.UG.length - 1) z5)) :
    ∃ r, r < G.BC.length ∧ uv (G.UG.getD (G.BC.getD r z7).1 z5) < b ∧ b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) := by
  obtain ⟨hlen, hhead, hlast, hcons, _⟩ := bcOK_spec G hbc
  have key : ∀ r, r < G.BC.length → b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) →
      ∃ r', r' < G.BC.length ∧ uv (G.UG.getD (G.BC.getD r' z7).1 z5) < b ∧ b ≤ uv (G.UG.getD (G.BC.getD r' z7).2.1 z5) := by
    intro r
    induction r with
    | zero => intro h0 hb; exact ⟨0, h0, by rw [hhead]; exact hb0, hb⟩
    | succ r ih =>
      intro hr hb
      by_cases hc : b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5)
      · exact ih (by omega) hc
      · push_neg at hc
        refine ⟨r + 1, hr, ?_, hb⟩
        rw [← hcons r hr]; exact hc
  exact key (G.BC.length - 1) (by omega) (by rw [hlast]; exact hbL)
set_option maxHeartbeats 2000000 in
lemma block_end_le (G : GD) (hbc : bcOK G = true) : ∀ r, r < G.BC.length → (G.BC.getD r z7).2.1 ≤ G.UG.length - 1 := by
  obtain ⟨hlen, _, hlast, hcons, hlt⟩ := bcOK_spec G hbc
  have key : ∀ d r, r + d = G.BC.length - 1 → (G.BC.getD r z7).2.1 ≤ (G.BC.getD (G.BC.length - 1) z7).2.1 := by
    intro d
    induction d with
    | zero => intro r hr; rw [show r = G.BC.length - 1 by omega]
    | succ d ih =>
      intro r hr
      have h1 := ih (r + 1) (by omega)
      have h2 := hcons r (by omega)
      have h3 := hlt (r + 1) (by omega)
      omega
  intro r hr
  have := key (G.BC.length - 1 - r) r (by omega)
  omega
noncomputable def Vh (m k : ℕ) (u : ℝ) : ℝ := (m : ℝ) * Ah u ^ 2 * (Real.sqrt (1 + Ah u ^ 2) - Rh m k u) / (4 * Rh m k u) + 2 / 25
noncomputable def chh (τ y : ℝ) : ℝ := (τ * y - 1 + Real.exp (-(τ * y))) / 2
noncomputable def Kh (m : ℕ) (τ u : ℝ) : ℝ := ((m : ℝ) + 1) * (chh τ ((m : ℝ) / 2) - chh τ (Yh m 0 u)) - 2 * ∑ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Yh m 0 u + eh m k u)))) / 2 * eh m k u)
set_option maxHeartbeats 2000000 in
lemma Vh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Vh m k u = (m : ℝ) * Vnf m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have e := V_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs
  have e2 : Vh m k u = (m : ℝ) * (1 / Real.sinh (u / 2)) ^ 2 * (Real.sqrt (1 + (1 / Real.sinh (u / 2)) ^ 2) -
      Real.sqrt ((1 / Real.sinh (u / 2)) ^ 2 + ((k : ℝ) / m) ^ 2)) / (4 * Real.sqrt ((1 / Real.sinh (u / 2)) ^ 2 + ((k : ℝ) / m) ^ 2)) + 2 / 25 := rfl
  rw [e2, e]
  unfold Vnf
  have h1 := s1f_pos (Real.sinh (u / 2)); have h2 := skf_pos (Real.sinh (u / 2)) ((k : ℝ) / m)
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  first | (field_simp; ring) | field_simp
set_option maxHeartbeats 2000000 in
lemma Kh_eq (m : ℕ) (hm : 0 < m) (τ u : ℝ) (hu : 0 < u) : Kh m τ u = Ksf m (Real.sinh (u / 2)) τ := by
  unfold Kh chh Ksf
  rw [Yh0_eq m hm u hu]
  have hs : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) + eh m k u)))) / 2 * eh m k u) =
      ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) +
        ef m (Real.sinh (u / 2)) ((k : ℝ) / m))))) / 2 * ef m (Real.sinh (u / 2)) ((k : ℝ) / m)) := by
    intro k _; rw [eh_eq m k hm u hu]
  rw [Finset.sum_congr rfl hs]
set_option maxHeartbeats 2000000 in
theorem jensen_cell (m m2 p q sa Jl Sb mcr : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (hq : 0 < q) (hmcrm : mcr ≤ m)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a ≤ (p : ℝ) / q)
    (s0 sB : ℝ) (hs0 : 0 ≤ s0) (hs0a : s0 ≤ Real.sinh (a / 2)) (hsB : Real.sinh (b / 2) ≤ sB)
    (hSa : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D)
    (hPa : p * p * m2 * sa < 6 * (q * q) * Jl)
    (hJ : ∀ u, a < u → u < b → (m : ℝ) ^ 3 * Jl / D ≤ Jh m u)
    (hSb : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) -
        ef m sB ((k : ℝ) / m)))) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D)
    (hPb : ∀ u, a < u → u ≤ b → ∀ S : ℝ, S ≤ (m : ℝ) ^ 4 * Sb / D → (b - a) ^ 4 / 24 * S < Ksf m (Real.sinh (u / 2)) (b - a)) :
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vh m k u ≤ Vm k ∧ lo k ≤ max 0 (Yh m k u - eh m k u)) ∧
      IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jh m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kh m (b - a) u := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < b - a := by linarith
  refine ⟨fun k => (m : ℝ) * Vnf m s0 ((k : ℝ) / m), fun k => max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)),
    ?_, ?_, ?_, ?_⟩
  · intro k u hk1 hkm hau hub
    beta_reduce
    have hu : 0 < u := by linarith
    have hsu : Real.sinh (a / 2) ≤ Real.sinh (u / 2) := sinh_half_mono hau.le
    have hsub : Real.sinh (u / 2) ≤ sB := le_trans (sinh_half_mono hub) hsB
    have hsu0 : 0 < Real.sinh (u / 2) := sinh_half_pos u hu
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hkm.le
    have hκ2 : ((k : ℝ) / m) ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [Vh_eq m k hm u hu]
      exact mul_le_mul_of_nonneg_left (Vnf_anti (m : ℝ) ((k : ℝ) / m) hs0 (le_trans hs0a hsu) hκ2) hmR.le
    · rw [Yh_eq m k hm u hu, eh_eq m k hm u hu]
      apply max_le_max (le_refl 0)
      have hn0 := nf_nonneg s0 ((k : ℝ) / m) hs0 hκ2
      have hnm := nf_mono ((k : ℝ) / m) hs0 (le_trans hs0a hsu) hκ2
      have hmc : (mcr : ℝ) ≤ m := by exact_mod_cast hmcrm
      have h1 : (mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) ≤ (m : ℝ) / 2 * nf (Real.sinh (u / 2)) ((k : ℝ) / m) := by
        have := mul_le_mul hmc hnm hn0 hmR.le
        linarith
      have h2 := Ytf_ge (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hmR hsu0.le hκ2
      have h3 := ef_mono (m : ℝ) hmR ((k : ℝ) / m) hsu0.le hsub
      linarith
  · exact Jh_intervalIntegrable m hm a b ha hab.le
  · beta_reduce
    have hI := integral_ge_of_ge (fun u => Jh m u) a b ((m : ℝ) ^ 3 * Jl / D) hab.le (Jh_intervalIntegrable m hm a b ha hab.le) hJ
    exact Pa_real hq hPa hτ0 hτ hmR (by exact_mod_cast hmm) hSa hI
  · intro u hau hub
    beta_reduce
    have hu : 0 < u := by linarith
    rw [Kh_eq m hm (b - a) u hu]
    exact hPb u hau hub _ hSb
set_option maxHeartbeats 2000000 in
lemma sb_of_sbExp (m : ℕ) (s0 sB τ ta : ℝ) (mcr Sb : ℕ) (hta : ta ≤ τ)
    (h : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
        Real.exp (-(ta * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤ (m : ℝ) ^ 4 * Sb / D) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
        ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h
  rw [Finset.mem_Ico] at hk
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by linarith
  have hl := le_max_left 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m))
  have hE : Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤
      Real.exp (-(ta * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e : ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
      ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 = ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
      Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hE (mul_nonneg hN (sq_nonneg _))
set_option maxHeartbeats 2000000 in
lemma sb_of_sa (m : ℕ) (s0 sB τ : ℝ) (mcr sa : ℕ) (hτ : 0 ≤ τ)
    (h : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
        ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h
  rw [Finset.mem_Ico] at hk
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by linarith
  have hl := le_max_left 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m))
  have hE : Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hV : (0 : ℝ) ≤ ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 := mul_nonneg hN (sq_nonneg _)
  have e : ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
      ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 = ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
      Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) := by ring
  rw [e]
  calc _ ≤ ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hE hV
    _ = _ := by ring
set_option maxHeartbeats 2000000 in
theorem blockB_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) :
    ((blockVal ex cells S1 S2 mc m2).2.2.1 : ℝ) ≤ ((m : ℝ) * (1 / 2) * g0f m s) * D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, _, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hY := mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have e : (blockVal ex cells S1 S2 mc m2).2.2.1 =
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1).1 := rfl
  rw [e]
  exact hY.1
def GridOK (ex : Bool) (m2 m : ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true)
set_option maxHeartbeats 2000000 in
theorem blockJ_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) (hJ : 0 < (blockVal ex cells S1 S2 mc m2).1) :
    ((blockVal ex cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockJ_sound cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg hJ
  · subst hex; exact blockJ_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg hJ
set_option maxHeartbeats 2000000 in
theorem blockD_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) (hJ : 0 < (blockVal ex cells S1 S2 mc m2).2.1) :
    ((blockVal ex cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockD_sound cells S1 S2 mc m2 m hmc hlo hhi s hsp hS hg hJ
  · subst hex; exact blockD_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hsp hS hg hJ
set_option maxHeartbeats 2000000 in
theorem blockJ2_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) :
    J2f m s ≤ ((blockVal ex cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockJ2_sound cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg
  · subst hex; exact blockJ2_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg
set_option maxHeartbeats 2000000 in
lemma grid_code (G : GD) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true) (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (c : ℕ) : GridOK (G.ex c) G.m2 m (G.grid c) := by
  by_cases h0 : c = 0
  · subst h0
    have e1 : G.grid 0 = G.gc := rfl
    have e2 : G.ex 0 = false := rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgc⟩
  by_cases h1 : c = 1
  · subst h1
    have e1 : G.grid 1 = G.gm := rfl
    have e2 : G.ex 1 = false := rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgm⟩
  by_cases h2 : c = 2
  · subst h2
    have e1 : G.grid 2 = G.gf := rfl
    have e2 : G.ex 2 = G.xf := rfl
    rw [e1, e2]
    rcases hgf with ⟨hx, hg⟩ | ⟨hx, he, hg⟩
    · rw [hx]; exact Or.inl ⟨rfl, hg⟩
    · have hm : m = G.m2 := by omega
      rw [hx, hm]; exact Or.inr ⟨rfl, hg⟩
  · have b0 : Nat.beq c 0 = false := by
      cases h : Nat.beq c 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h0
    have b1 : Nat.beq c 1 = false := by
      cases h : Nat.beq c 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h1
    have b2 : Nat.beq c 2 = false := by
      cases h : Nat.beq c 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h2
    have e1 : G.grid c = G.gd := by unfold GD.grid; rw [b0, b1, b2]; rfl
    have e2 : G.ex c = false := by unfold GD.ex; rw [b2]; rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgd⟩
def H4C (m : ℕ) (a b : ℝ) : Prop :=
  (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yh m k b + eh m k b)) + 2 <
      ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
  ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vh m k u ≤ Vm k ∧ lo k ≤ max 0 (Yh m k u - eh m k u)) ∧
      IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jh m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kh m (b - a) u
set_option maxHeartbeats 2000000 in
lemma getD_take {α : Type} (d : α) : ∀ (l : List α) (n k : ℕ), k < n → (l.take n).getD k d = l.getD k d
  | [], n, k, _ => by simp
  | _ :: _, 0, k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, _ + 1, 0, _ => by simp
  | x :: r, n + 1, k + 1, h => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take d r n k (by omega)
set_option maxHeartbeats 2000000 in
lemma minJn_le_init : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (init : ℕ), minJn L init ≤ init
  | [], _ => le_refl _
  | b :: r, init => le_trans (minJn_le_init r _) (min_le_left _ _)
set_option maxHeartbeats 2000000 in
lemma minJn_le : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (init : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), x ∈ L → minJn L init ≤ x.2.2.2.1
  | [], _, x, h => by simp at h
  | b :: r, init, x, h => by
    rcases List.mem_cons.mp h with e | h'
    · subst e; exact le_trans (minJn_le_init r _) (min_le_right _ _)
    · exact minJn_le r _ x h'
set_option maxHeartbeats 2000000 in
lemma taumax_ok (h : Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D = true) :
    2 * Real.log 3 ≤ 21973 / 10000 := by
  have hD := D_pos
  have h1 : 3 * expnegUp (Nat.div (Nat.mul 21973 D) 20000) ≤ D := by
    have := h; simp only [Nat.ble_eq] at this; rw [Nat.mul_eq] at this; exact this
  have h1R : (3 : ℝ) * (expnegUp (Nat.div (Nat.mul 21973 D) 20000) : ℝ) ≤ D := by exact_mod_cast h1
  have hz : ((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) ≤ 21973 / 20000 * D := by
    have := (Nat.cast_div_le : (((Nat.mul 21973 D) / 20000 : ℕ) : ℝ) ≤ ((Nat.mul 21973 D : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))
    rw [Nat.mul_eq] at this ⊢
    push_cast at this ⊢
    have e : (21973 : ℝ) * D / 20000 = 21973 / 20000 * D := by ring
    rw [e] at this; exact this
  have h2 := expnegUp_ge (Nat.div (Nat.mul 21973 D) 20000)
  have h3 : Real.exp (-(21973 / 20000 : ℝ)) ≤ Real.exp (-(((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) / D)) := by
    apply Real.exp_le_exp.mpr
    have : ((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) / D ≤ 21973 / 20000 := by rw [div_le_iff₀ hD]; exact hz
    linarith
  have h4 : 3 * Real.exp (-(21973 / 20000 : ℝ)) ≤ 1 := by
    have : (D : ℝ) * (3 * Real.exp (-(21973 / 20000 : ℝ))) ≤ D * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hD
  have h5 : (3 : ℝ) ≤ Real.exp (21973 / 20000) := by
    have e : Real.exp (21973 / 20000 : ℝ) * Real.exp (-(21973 / 20000 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-(21973 / 20000 : ℝ))
    nlinarith
  have h6 : Real.log 3 ≤ 21973 / 20000 := (Real.log_le_iff_le_exp (by norm_num)).mpr h5
  linarith
set_option maxHeartbeats 2000000 in
lemma planOK_spec (G : GD) (h : planOK G = true) :
    1 ≤ G.m1 ∧ G.m1 ≤ G.m2 ∧ (G.UG.getD 0 z5).1 = 0 ∧ (∀ i, i < G.UG.length → ptOK G.m1 (G.UG.getD i z5) = true) ∧
      (G.UG.zip G.UG.tail).all (fun p => ugOK p.1 p.2) = true ∧ bcOK G = true ∧ Nat.ble G.SA.length (Nat.mul 8 G.np) = true ∧
      2025 * G.m2 ^ 3 * D ^ 4 < 208 * (G.UG.getD (G.UG.length - 1) z5).2.2.1 ^ 4 ∧
      Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D = true := by
  unfold planOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, h9⟩, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, h10⟩
  · simp only [Nat.ble_eq] at h1; exact h1
  · simp only [Nat.ble_eq] at h2; exact h2
  · rw [← headD_eq_getD]; simp only [Nat.beq_eq] at h3; exact h3
  · intro i hi; rw [List.all_eq_true] at h4; exact h4 _ (getD_mem z5 G.UG i hi)
  · rw [← getLastD_eq_getD]; simp only [Nat.blt_eq, Nat.mul_eq, Nat.pow_eq] at h9; exact h9
set_option maxHeartbeats 2000000 in
lemma rowOK_spec {G : GD} {r ia ib : ℕ} {dd : Bool} {tp tq : ℕ} {cells : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : rowOK G r ia ib dd tp tq cells = true) :
    0 < tq ∧ (dd = true → ddOK false G.gd (G.UG.getD ia z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ia z5).2.2.2.2 G.m2 tp tq = true) ∧
      chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq = true ∧
      (dd = true ∨ (G.UG.getD ib z5).1 * tq ≤ tp * (G.UG.getD ib z5).2.1 ∨ 21973 * tq ≤ tp * 10000) ∧
      ∀ c ∈ cells, cellOK G r ia ib (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)) c = true := by
  have h' : (Nat.blt 0 tq && (!dd || ddOK false G.gd (G.UG.getD ia z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ia z5).2.2.2.2 G.m2 tp tq) &&
      chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq &&
      (dd || Nat.ble (Nat.mul (G.UG.getD ib z5).1 tq) (Nat.mul tp (G.UG.getD ib z5).2.1) || Nat.ble (Nat.mul 21973 tq) (Nat.mul tp 10000)) &&
      cells.all (cellOK G r ia ib (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · simp only [Nat.blt_eq] at h1; exact h1
  · intro hd; rw [hd] at h2; simpa using h2
  · simp only [Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq] at h4
    rcases h4 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [List.all_eq_true] at h5; exact h5
def pbF (p q m2 : ℕ) : ℕ × ℕ :=
  if Nat.blt (Nat.mul 2 q) (Nat.mul p m2) then (Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)), Nat.mul (Nat.mul p m2) (Nat.mul p m2))
  else (Nat.sub (Nat.mul 6 q) (Nat.mul p m2), Nat.mul 12 q)
set_option maxHeartbeats 2000000 in
lemma pbF_le_fJ (p q m2 : ℕ) (hq : 0 < q) (hp : 0 < p) (hm2 : 0 < m2) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ (p : ℝ) * m2 / (2 * q)) :
    ((pbF p q m2).1 : ℝ) / (pbF p q m2).2 ≤ fJ x ∧ 0 < (pbF p q m2).2 := by
  have h := F_le_fJ p q m2 hq hp hm2 x hx0 hx
  unfold pbF
  split
  · rename_i hc
    rw [if_pos hc] at h
    exact ⟨h, Nat.mul_pos (Nat.mul_pos hp hm2) (Nat.mul_pos hp hm2)⟩
  · rename_i hc
    rw [if_neg hc] at h
    exact ⟨h, Nat.mul_pos (by norm_num) hq⟩
set_option maxHeartbeats 2000000 in
lemma pbOK_spec {p q m2 Sb : ℕ} {blks : List (ℕ × ℕ × ℕ)} (h : pbOK p q m2 Sb blks = true) (bb : ℕ × ℕ × ℕ) (hb : bb ∈ blks) :
    (0 < bb.1 ∧ expnegUp (Nat.div (Nat.mul p bb.2.1) q) < D ∧
      2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - expnegUp (Nat.div (Nat.mul p bb.2.1) q)) * bb.1)) ∨
    8 * m2 * (pbF p q m2).2 * (p * p * (m2 * Sb) + 24 * (q * q) * bb.2.2) < 24 * (q * q) * D * (m2 + 1) * (pbF p q m2).1 := by
  have h' : blks.all (fun b =>
      (Nat.blt 0 b.1 && Nat.blt (expnegUp (Nat.div (Nat.mul p b.2.1) q)) D &&
        Nat.blt (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow p 3)) (Nat.mul m2 m2)) (Nat.mul Sb D))
          (Nat.mul (Nat.mul 24 (Nat.pow q 3)) (Nat.mul (Nat.sub D (expnegUp (Nat.div (Nat.mul p b.2.1) q))) b.1)))
      || Nat.blt (Nat.mul (Nat.mul (Nat.mul 8 m2) (pbF p q m2).2) (Nat.add (Nat.mul (Nat.mul p p) (Nat.mul m2 Sb)) (Nat.mul (Nat.mul 24 (Nat.mul q q)) b.2.2)))
           (Nat.mul (Nat.mul (Nat.mul 24 (Nat.mul q q)) D) (Nat.mul (Nat.add m2 1) (pbF p q m2).1))) = true := h
  rw [List.all_eq_true] at h'
  have hx := h' bb hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.add_eq] at hx
  rcases hx with ⟨⟨h1, h2⟩, h3⟩ | h4
  · exact Or.inl ⟨h1, by rw [Nat.mul_eq]; exact h2, by rw [Nat.mul_eq]; exact h3⟩
  · right
    rw [Nat.mul_assoc (24 * (q * q) * D)]
    exact h4
set_option maxHeartbeats 2000000 in
lemma i0OK_real {un0 ud0 una uda p q i0 : ℕ} (h : i0OK un0 ud0 una uda p q i0 = true) (hud0 : 0 < ud0) (huda : 0 < uda) (hq : 0 < q) :
    i0 = 0 ∨ (un0 : ℝ) / ud0 + (p : ℝ) / q ≤ (una : ℝ) / uda := by
  unfold i0OK at h
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have h0 : (0 : ℝ) < ud0 := by exact_mod_cast hud0
    have ha : (0 : ℝ) < uda := by exact_mod_cast huda
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hR : (un0 : ℝ) * uda * q + p * ud0 * uda ≤ una * ud0 * q := by exact_mod_cast h
    have e : (un0 : ℝ) / ud0 + (p : ℝ) / q = ((un0 : ℝ) * uda * q + p * ud0 * uda) / (ud0 * uda * q) := by
      first | (field_simp; ring) | field_simp
    have e2 : (una : ℝ) / uda = (una * ud0 * q) / (ud0 * uda * q) := by
      first | (field_simp; ring) | field_simp
    rw [e, e2]
    exact div_le_div_of_nonneg_right hR (by positivity)
set_option maxHeartbeats 2000000 in
lemma block_find_le (G : GD) (hbc : bcOK G = true) (u : ℝ) (hu0 : uv (G.UG.getD 0 z5) < u) :
    ∀ r, r < G.BC.length → u ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) →
      ∃ k, k ≤ r ∧ uv (G.UG.getD (G.BC.getD k z7).1 z5) < u ∧ u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5) := by
  obtain ⟨hlen, hhead, hlast, hcons, _⟩ := bcOK_spec G hbc
  intro r
  induction r with
  | zero => intro h0 hb; exact ⟨0, le_refl 0, by rw [hhead]; exact hu0, hb⟩
  | succ r ih =>
    intro hr hb
    by_cases hc : u ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5)
    · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hc
      exact ⟨k, by omega, h1, h2⟩
    · push_neg at hc
      refine ⟨r + 1, le_refl _, ?_, hb⟩
      rw [← hcons r hr]; exact hc
set_option maxHeartbeats 2000000 in
lemma block_start_mono (G : GD) (hbc : bcOK G = true) : ∀ k r, k < r → r < G.BC.length →
    (G.BC.getD k z7).2.1 ≤ (G.BC.getD r z7).1 := by
  obtain ⟨_, _, _, hcons, hlt⟩ := bcOK_spec G hbc
  intro k r hkr hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkr with h | h
    · have h1 := ih h (by omega)
      have h2 := hcons r hr
      have h3 := hlt r (by omega)
      omega
    · subst h; rw [hcons k hr]
set_option maxHeartbeats 2000000 in
theorem block_claims (G : GD) (hG : groupOK G) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true)
    (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (hub : ∀ x ∈ G.UG, x.1 * D ≤ 2 ^ 141 * x.2.1)
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (b : ℝ) (hq : 208 * Real.sinh (b / 2) ^ 4 ≤ 2025 * (m : ℝ) ^ 3)
    (k : ℕ) (hk : k < G.BC.length) (u : ℝ) (hu1 : uv (G.UG.getD (G.BC.getD k z7).1 z5) < u)
    (hu2 : u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5)) (hub2 : u ≤ b) :
    0 < u ∧
    (0 < (G.BC.getD k z7).2.2.2.1 → (m : ℝ) ^ 3 * ((G.BC.getD k z7).2.2.2.1 : ℝ) / D ≤ Jh m u) ∧
    (0 < (G.BC.getD k z7).2.2.2.2.1 → ((G.BC.getD k z7).2.2.2.2.1 : ℝ) / D ≤ Dbf m (Real.sinh (u / 2)) / (m : ℝ) ^ 2) ∧
    ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D ≤ (m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) ∧
    J2f m (Real.sinh (u / 2)) ≤ ((G.BC.getD k z7).2.2.2.2.2.2 : ℝ) / D := by
  obtain ⟨hplan, hblk, _, hrow⟩ := hG
  obtain ⟨h1m1, _, _, hpt, _, hbc, _, _, _⟩ := planOK_spec G hplan
  obtain ⟨_, _, _, _, hlt⟩ := bcOK_spec G hbc
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hend := block_end_le G hbc k hk
  have hst := hlt k hk
  have hbk := allR_true hblk k hk
  have hrk := allR_true hrow k hk
  have hb' : (Nat.beq (G.BC.getD k z7).2.2.1 4 || blockVal (G.ex (G.BC.getD k z7).2.2.1) (G.grid (G.BC.getD k z7).2.2.1)
      (G.UG.getD (G.BC.getD k z7).1 z5).2.2.1 (G.UG.getD (G.BC.getD k z7).2.1 z5).2.2.2.1 (G.UG.getD (G.BC.getD k z7).1 z5).2.2.2.2 G.m2 ==
      (G.BC.getD k z7).2.2.2) = true := hbk
  have hr' : (if Nat.beq (G.BC.getD k z7).2.2.1 4 = true then Nat.blt G.m2 (G.UG.getD (G.BC.getD k z7).1 z5).2.2.2.2
      else rowOK G k (G.BC.getD k z7).1 (G.BC.getD k z7).2.1 (G.RW.getD k zr).1 (G.RW.getD k zr).2.1 (G.RW.getD k zr).2.2.1
        (G.RW.getD k zr).2.2.2) = true := hrk
  generalize G.BC.getD k z7 = bk at hb' hr' hu1 hu2 hend hst ⊢
  obtain ⟨i, i2, code, Jn, Dn, B, J2c⟩ := bk
  dsimp only at hb' hr' hu1 hu2 hend hst ⊢
  have hi2 : i2 < G.UG.length := by omega
  have hi : i < G.UG.length := by omega
  have hpi := hpt i hi
  have hpi2 := hpt i2 hi2
  have hubi := hub _ (getD_mem z5 G.UG i hi)
  have hubi2 := hub _ (getD_mem z5 G.UG i2 hi2)
  have hMi := pt_mem hpi hubi
  have hMi2 := pt_mem hpi2 hubi2
  have hsi := ptOK_spec hpi
  have hu0 : 0 ≤ uv (G.UG.getD i z5) := by unfold uv; positivity
  have hu : 0 < u := lt_of_le_of_lt hu0 hu1
  have hrel : (G.UG.getD i z5).2.2.2.2 ≤ m := pt_rel hpi hubi m hm1 (le_trans hu1.le hub2) hq
  have hmc1 : 1 ≤ (G.UG.getD i z5).2.2.2.2 := le_trans h1m1 hsi.2.1
  have hc4 : Nat.beq code 4 = false := by
    cases hc : Nat.beq code 4
    · rfl
    · exfalso
      rw [hc, if_pos rfl] at hr'
      simp only [Nat.blt_eq] at hr'
      omega
  rw [hc4, Bool.false_or, beq_iff_eq] at hb'
  have hs0 : 0 < Real.sinh (u / 2) := sinh_half_pos u hu
  have hS : Mem (Real.sinh (u / 2)) ((G.UG.getD i z5).2.2.1, (G.UG.getD i2 z5).2.2.2.1) := by
    refine ⟨?_, ?_⟩
    · exact le_trans hMi.1 (mul_le_mul_of_nonneg_right (sinh_half_mono hu1.le) hD.le)
    · exact le_trans (mul_le_mul_of_nonneg_right (sinh_half_mono hu2) hD.le) hMi2.2
  have hgr := grid_code G hgc hgm hgd hgf m hm1 hm2 code
  have e1 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).1 = Jn := by
    rw [hb']
  have e2 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.1 = Dn := by
    rw [hb']
  have e3 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.2.1 = B := by
    rw [hb']
  have e4 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.2.2 = J2c := by
    rw [hb']
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro hJ
    have h := blockJ_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS hgr (by rw [e1]; exact hJ)
    rw [e1] at h
    rw [Jh_eq m hm u hu]
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
    have h' := (div_le_div_iff₀ hD hm3).mp h
    rw [div_le_iff₀ hD]
    linarith
  · intro hDn
    have h := blockD_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0 hS hgr (by rw [e2]; exact hDn)
    rw [e2] at h
    exact h
  · have h := blockB_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS
    rw [e3] at h
    rw [div_le_iff₀ hD]
    exact h
  · have h := blockJ2_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS hgr
    rw [e4] at h
    exact h
set_option maxHeartbeats 2000000 in
lemma blk_mem_take (G : GD) (r k : ℕ) (hkr : k ≤ r) (hk : k < G.BC.length) : G.BC.getD k z7 ∈ G.BC.take (Nat.add r 1) := by
  rw [← getD_take z7 G.BC (Nat.add r 1) k (by rw [Nat.add_eq]; omega)]
  exact getD_mem z7 _ k (by rw [List.length_take, Nat.add_eq]; omega)
set_option maxHeartbeats 2000000 in
theorem group_H4 (G : GD) (hG : groupOK G) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true)
    (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (hub : ∀ x ∈ G.UG, x.1 * D ≤ 2 ^ 141 * x.2.1) (hsa : ∀ x ∈ G.SA, x.1 < G.UG.length)
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  have hG' := hG
  obtain ⟨hplan, _, hpts, hrow⟩ := hG
  obtain ⟨h1m1, h1m2, hU0, hpt, hug, hbc, hnp, hlast, htm⟩ := planOK_spec G hplan
  obtain ⟨hlen, _, _, _, hlt⟩ := bcOK_spec G hbc
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 < b := by linarith
  have hσb := sinh_half_pos b hb0
  have hq := outer_quartic m hm _ hσb hout
  have hτ0 : 0 < b - a := by linarith
  have hTM := taumax_ok htm
  have hUlen : 1 ≤ G.UG.length := by
    have := block_end_le G hbc 0 hlen; have := hlt 0 hlen; omega
  have hpos : ∀ i, i < G.UG.length → 0 < (G.UG.getD i z5).2.1 := fun i hi => (ptOK_spec (hpt i hi)).1
  have hptm : ∀ i, i < G.UG.length → Mem (Real.sinh (uv (G.UG.getD i z5) / 2)) ((G.UG.getD i z5).2.2.1, (G.UG.getD i z5).2.2.2.1) :=
    fun i hi => pt_mem (hpt i hi) (hub _ (getD_mem z5 G.UG i hi))
  have huv0 : uv (G.UG.getD 0 z5) = 0 := by unfold uv; rw [hU0]; simp
  have hmono := ug_mono G.UG hpos hug
  have hbL : b ≤ uv (G.UG.getD (G.UG.length - 1) z5) := by
    by_contra hc; push_neg at hc
    have hM := hptm (G.UG.length - 1) (by omega)
    have := rel_core m hM.1 (sinh_half_mono hc.le) hq hlast
    omega
  obtain ⟨r, hr, hra, hrb⟩ := block_find G hbc b (by rw [huv0]; exact hb0) hbL
  have hendr := block_end_le G hbc r hr
  have hstr := hlt r hr
  have hrr := allR_true hrow r hr
  have hr' : (if Nat.beq (G.BC.getD r z7).2.2.1 4 = true then Nat.blt G.m2 (G.UG.getD (G.BC.getD r z7).1 z5).2.2.2.2
      else rowOK G r (G.BC.getD r z7).1 (G.BC.getD r z7).2.1 (G.RW.getD r zr).1 (G.RW.getD r zr).2.1 (G.RW.getD r zr).2.2.1
        (G.RW.getD r zr).2.2.2) = true := hrr
  generalize G.RW.getD r zr = w at hr'
  obtain ⟨dd, tp, tq, cells⟩ := w
  dsimp only at hr'
  have hrb' : b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) := hrb
  generalize hBr : G.BC.getD r z7 = br at hr' hra hrb hendr hstr
  obtain ⟨ia, ib, code, Jn0, Dn0, B0, J2c0⟩ := br
  dsimp only at hr' hra hrb hendr hstr
  have hib : ib < G.UG.length := by omega
  have hia : ia < G.UG.length := by omega
  have hpa := ptOK_spec (hpt ia hia)
  have hrel_a : (G.UG.getD ia z5).2.2.2.2 ≤ m := pt_rel (hpt ia hia) (hub _ (getD_mem z5 G.UG ia hia)) m hm1 hra.le hq
  have hmc1_a : 1 ≤ (G.UG.getD ia z5).2.2.2.2 := le_trans h1m1 hpa.2.1
  have hc4 : Nat.beq code 4 = false := by
    cases hc : Nat.beq code 4
    · rfl
    · exfalso
      rw [hc, if_pos rfl] at hr'
      simp only [Nat.blt_eq] at hr'
      omega
  rw [hc4, if_neg Bool.false_ne_true] at hr'
  obtain ⟨htq, hddimp, hchain, hthird, hcells⟩ := rowOK_spec hr'
  have htqR : (0 : ℝ) < tq := by exact_mod_cast htq
  have hMa := hptm ia hia
  have hMb := hptm ib hib
  by_cases hDD : dd = true ∧ (tp : ℝ) / tq ≤ b - a
  · -- diagonal dominance at τ ≥ τ_D
    left
    have hSb : Mem (Real.sinh (b / 2)) ((G.UG.getD ia z5).2.2.1, (G.UG.getD ib z5).2.2.2.1) := by
      refine ⟨?_, ?_⟩
      · exact le_trans hMa.1 (mul_le_mul_of_nonneg_right (sinh_half_mono hra.le) hD.le)
      · exact le_trans (mul_le_mul_of_nonneg_right (sinh_half_mono hrb) hD.le) hMb.2
    exact dd_H4 G.gd _ _ _ G.m2 tp tq m hmc1_a hrel_a hm2 htq hgd (hddimp hDD.1) b hb0 hSb (b - a) hDD.2
  · -- Jensen cells
    right
    have hτD : b - a ≤ (tp : ℝ) / tq := by
      rcases hthird with hd | h3 | h3
      · have : ¬ ((tp : ℝ) / tq ≤ b - a) := fun h => hDD ⟨hd, h⟩
        push_neg at this; exact this.le
      · have hR : ((G.UG.getD ib z5).1 : ℝ) * tq ≤ tp * (G.UG.getD ib z5).2.1 := by exact_mod_cast h3
        have hpib : (0 : ℝ) < (G.UG.getD ib z5).2.1 := by exact_mod_cast hpos ib hib
        have : uv (G.UG.getD ib z5) ≤ (tp : ℝ) / tq := by
          unfold uv; rw [div_le_div_iff₀ hpib htqR]; linarith
        linarith
      · have hR : (21973 : ℝ) * tq ≤ tp * 10000 := by exact_mod_cast h3
        have : (21973 : ℝ) / 10000 ≤ tp / tq := by rw [div_le_div_iff₀ (by norm_num) htqR]; linarith
        linarith
    obtain ⟨c4, hc4mem, hta_pos, htb_pos, hta, htb⟩ :=
      chainP_find (b - a) _ 0 1 tp tq one_pos hchain (by rw [Nat.cast_zero, zero_div]; exact hτ0) hτD
    rw [List.mem_map] at hc4mem
    obtain ⟨c, hcmem, hceq⟩ := hc4mem
    subst hceq
    have hcell := hcells c hcmem
    obtain ⟨tap, taq, tbp, tbq, i0, e⟩ := c
    dsimp only at hta_pos htb_pos hta htb hcell
    have hc' : (hasSA G.SA i0 && i0OK (G.UG.getD i0 z5).1 (G.UG.getD i0 z5).2.1 (G.UG.getD ia z5).1 (G.UG.getD ia z5).2.1 tbp tbq i0 &&
        Nat.blt (Nat.mul (Nat.mul (Nat.mul tbp tbp) G.m2) (lookSA G.SA i0)) (Nat.mul (Nat.mul 6 (Nat.mul tbq tbq)) (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3))) &&
        (if Nat.beq e 0 = true then pbOK tbp tbq G.m2 (lookSA G.SA i0)
            (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2)))
          else pbOK tbp tbq G.m2 (sbExp (G.ex e) (G.grid e) (ptLists (G.grid e) (G.UG.getD i0 z5).2.2.1 (G.UG.getD i0 z5).2.2.2.1 (G.UG.getD i0 z5).2.2.2.2 G.m1 G.m2)
              (ptLists (G.grid e) (G.UG.getD ib z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ib z5).2.2.2.2 G.m1 G.m2) tap taq (G.UG.getD ia z5).2.2.2.2)
            (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))))) = true := hcell
    simp only [Bool.and_eq_true] at hc'
    obtain ⟨⟨⟨hhas, hi0ok⟩, hPaB⟩, hpb⟩ := hc'
    obtain ⟨x, hxmem, hx1, hx2⟩ := lookSA_mem G.SA i0 hhas
    have hi0 : i0 < G.UG.length := by rw [← hx1]; exact hsa x hxmem
    have hsaE := sa_entry G hnp hpts x hxmem
    rw [hx1] at hsaE
    have hp0 := ptOK_spec (hpt i0 hi0)
    have hM0 := hptm i0 hi0
    have hu0a : uv (G.UG.getD i0 z5) ≤ a := by
      rcases i0OK_real hi0ok hp0.1 hpa.1 htb_pos with h0 | h0
      · subst h0; rw [huv0]; exact ha
      · have : uv (G.UG.getD i0 z5) + (tbp : ℝ) / tbq ≤ uv (G.UG.getD ia z5) := h0
        linarith
    have hu00 : 0 ≤ uv (G.UG.getD i0 z5) := by unfold uv; positivity
    have hrel0 : (G.UG.getD i0 z5).2.2.2.2 ≤ m := pt_rel (hpt i0 hi0) (hub _ (getD_mem z5 G.UG i0 hi0)) m hm1 (by linarith) hq
    have hmc10 : 1 ≤ (G.UG.getD i0 z5).2.2.2.2 := le_trans h1m1 hp0.2.1
    have hs0 : 0 ≤ Real.sinh (uv (G.UG.getD i0 z5) / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have hs0a : Real.sinh (uv (G.UG.getD i0 z5) / 2) ≤ Real.sinh (a / 2) := sinh_half_mono hu0a
    have hsB : Real.sinh (b / 2) ≤ Real.sinh (uv (G.UG.getD ib z5) / 2) := sinh_half_mono hrb
    have hsB0 : 0 ≤ Real.sinh (uv (G.UG.getD ib z5) / 2) := le_trans hσb.le hsB
    have hSa := pointSa_sound G.gm _ _ _ G.m1 G.m2 m hmc10 hrel0 hm2 _ hs0 hM0 hgm
    rw [hsaE, ← hx2] at hSa
    have hPa : tbp * tbp * G.m2 * lookSA G.SA i0 < 6 * (tbq * tbq) * minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) := by
      simpa only [Nat.blt_eq, Nat.mul_eq] using hPaB
    have hJl0 : 0 < minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) := by
      rcases Nat.eq_zero_or_pos (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)) with h | h
      · rw [h] at hPa; simp at hPa
      · exact h
    have hτq : b - a ≤ (tbp : ℝ) / tbq := htb
    have htbp : 0 < tbp := by
      rcases Nat.eq_zero_or_pos tbp with h | h
      · rw [h] at hτq; simp at hτq; linarith
      · exact h
    have hfind : ∀ u, 0 < u → u ≤ b → ∃ k, k ≤ r ∧ uv (G.UG.getD (G.BC.getD k z7).1 z5) < u ∧
        u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5) :=
      fun u hu hub' => block_find_le G hbc u (by rw [huv0]; exact hu) r hr (le_trans hub' hrb')
    have hJ : ∀ u, a < u → u < b → (m : ℝ) ^ 3 * (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) / D ≤ Jh m u := by
      intro u hau hub'
      obtain ⟨k, hkr, hk1, hk2⟩ := hfind u (by linarith) hub'.le
      have hk : k < G.BC.length := by omega
      have hcl := block_claims G hG' hgc hgm hgd hgf hub m hm1 hm2 b hq k hk u hk1 hk2 hub'.le
      have hle := minJn_le (G.BC.take (Nat.add r 1)) (Nat.pow D 3) (G.BC.getD k z7) (blk_mem_take G r k hkr hk)
      have h1 := hcl.2.1 (lt_of_lt_of_le hJl0 hle)
      have hleR : (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) ≤ ((G.BC.getD k z7).2.2.2.1 : ℝ) := by exact_mod_cast hle
      have : (m : ℝ) ^ 3 * (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) / D ≤ (m : ℝ) ^ 3 * ((G.BC.getD k z7).2.2.2.1 : ℝ) / D := by
        apply div_le_div_of_nonneg_right _ hD.le
        exact mul_le_mul_of_nonneg_left hleR (by positivity)
      linarith
    obtain ⟨Sb, hSbB, hpbB⟩ : ∃ Sb : ℕ,
        ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * max 0 (((G.UG.getD ia z5).2.2.2.2 : ℝ) / 2 *
          nf (Real.sinh (uv (G.UG.getD i0 z5) / 2)) ((k : ℝ) / m) - ef m (Real.sinh (uv (G.UG.getD ib z5) / 2)) ((k : ℝ) / m)))) *
          ((m : ℝ) * Vnf m (Real.sinh (uv (G.UG.getD i0 z5) / 2)) ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D ∧
        pbOK tbp tbq G.m2 Sb (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map
          (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))) = true := by
      by_cases he : Nat.beq e 0 = true
      · rw [if_pos he] at hpb
        exact ⟨_, sb_of_sa m _ _ (b - a) _ _ hτ0.le hSa, hpb⟩
      · rw [if_neg he] at hpb
        have hsb := sbExp_sound (G.ex e) (G.grid e) (G.UG.getD i0 z5).2.2.1 (G.UG.getD i0 z5).2.2.2.1 (G.UG.getD i0 z5).2.2.2.2
          (G.UG.getD ib z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ib z5).2.2.2.2 G.m1 G.m2 tap taq (G.UG.getD ia z5).2.2.2.2 m hmc10 hrel0 hm2 h1m1 hm1
          hmc1_a hrel_a hta_pos _ _ hs0 hsB0 hM0 hMb (grid_code G hgc hgm hgd hgf m hm1 hm2 e)
        exact ⟨_, sb_of_sbExp m _ _ (b - a) ((tap : ℝ) / taq) _ _ hta hsb, hpb⟩
    have hPb : ∀ u, a < u → u ≤ b → ∀ S : ℝ, S ≤ (m : ℝ) ^ 4 * Sb / D → (b - a) ^ 4 / 24 * S < Ksf m (Real.sinh (u / 2)) (b - a) := by
      intro u hau hub' S hS
      obtain ⟨k, hkr, hk1, hk2⟩ := hfind u (by linarith) hub'
      have hk : k < G.BC.length := by omega
      have hcl := block_claims G hG' hgc hgm hgd hgf hub m hm1 hm2 b hq k hk u hk1 hk2 hub'
      obtain ⟨hu, _, hDcl, hBcl, hJ2cl⟩ := hcl
      have hsu := sinh_half_pos u hu
      have hendk := block_end_le G hbc k hk
      have hi0k : i0 < (G.BC.getD k z7).2.1 := by
        by_contra hcon; push_neg at hcon
        have := (hmono _ _ hcon (by omega)).1
        linarith
      have hmemBL : ((G.BC.getD k z7).2.2.2.2.1, (G.BC.getD k z7).2.2.2.2.2.1, (G.BC.getD k z7).2.2.2.2.2.2) ∈
          ((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2)) := by
        rw [List.mem_map]
        refine ⟨G.BC.getD k z7, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨blk_mem_take G r k hkr hk, by simp only [Nat.blt_eq]; exact hi0k⟩
      rcases pbOK_spec hpbB _ hmemBL with ⟨hDn, heb, hokI⟩ | hokII
      · dsimp only at hDn heb hokI
        have hebE : (D : ℝ) * Real.exp (-((tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D))) ≤
            (expnegUp (Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq) : ℝ) := by
          refine le_trans ?_ (expnegUp_ge _)
          apply mul_le_mul_of_nonneg_left _ hD.le
          apply Real.exp_le_exp.mpr
          have hz : ((Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq : ℕ) : ℝ) ≤
              (tbp : ℝ) * ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / tbq := by
            have := (Nat.cast_div_le : (((Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) / tbq : ℕ) : ℝ) ≤
              ((Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1 : ℕ) : ℝ) / ((tbq : ℕ) : ℝ))
            rw [Nat.mul_eq] at this ⊢; push_cast at this ⊢; exact this
          have hz' : ((Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq : ℕ) : ℝ) / D ≤
              (tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D) := by
            have e : (tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D) =
                (tbp : ℝ) * ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / tbq / D := by ring
            rw [e]; exact div_le_div_of_nonneg_right hz hD.le
          linarith
        exact Pb_of_okI (by omega) htbp hDn hokI heb hebE m hm hm2 _ (b - a) hsu hτ0 hτq hBcl (hDcl hDn) hS
      · dsimp only at hokII
        have hm2p : 0 < G.m2 := by omega
        have hx0 : 0 < (b - a) * m / 2 := by have := mul_pos hτ0 hmR; linarith
        have hx : (b - a) * m / 2 ≤ (tbp : ℝ) * G.m2 / (2 * tbq) := by
          have hmm' : (m : ℝ) ≤ G.m2 := by exact_mod_cast hm2
          have h1 : (b - a) * m ≤ (tbp : ℝ) / tbq * G.m2 := mul_le_mul hτq hmm' hmR.le (by positivity)
          have e : (tbp : ℝ) * G.m2 / (2 * tbq) = (tbp : ℝ) / tbq * G.m2 / 2 := by ring
          rw [e]; linarith
        obtain ⟨hF, hFd⟩ := pbF_le_fJ tbp tbq G.m2 (by omega) htbp hm2p _ hx0 hx
        exact Pb_of_okII (by omega) hFd hokII m hm hm2 _ (b - a) hsu.le hτ0 hτq hJ2cl hF hS
    exact jensen_cell m G.m2 tbp tbq (lookSA G.SA i0) _ Sb _ hm hm2 (by omega) hrel_a a b ha hab hτq _ _ hs0 hs0a hsB hSa hPa hJ hSbB hPb
def leafOK (G : GD) : Bool :=
  gridOK1 G.m2 G.gc && gridOK1 G.m2 G.gm && gridOK1 G.m2 G.gd &&
  (if G.xf then Nat.beq G.m1 G.m2 && gridEx G.m2 G.gf else gridOK1 G.m2 G.gf) &&
  G.UG.all (fun x => Nat.ble (Nat.mul x.1 D) (Nat.mul (Nat.pow 2 141) x.2.1)) &&
  G.SA.all (fun x => Nat.blt x.1 G.UG.length)
set_option maxHeartbeats 2000000 in
theorem group_H4L (G : GD) (hG : groupOK G) (hL : leafOK G = true) (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  unfold leafOK at hL
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨⟨hgc, hgm⟩, hgd⟩, hgf⟩, hub⟩, hsa⟩ := hL
  refine group_H4 G hG hgc hgm hgd ?_ ?_ ?_ m hm1 hm2 a b ha hab hτ hout
  · cases hx : G.xf
    · rw [hx, if_neg Bool.false_ne_true] at hgf; exact Or.inl ⟨rfl, hgf⟩
    · rw [hx, if_pos rfl] at hgf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgf
      exact Or.inr ⟨rfl, hgf.1, hgf.2⟩
  · intro x hx
    rw [List.all_eq_true] at hub
    have h := hub x hx
    simp only [Nat.ble_eq, Nat.mul_eq, Nat.pow_eq] at h
    exact h
  · intro x hx
    rw [List.all_eq_true] at hsa
    have h := hsa x hx
    simp only [Nat.blt_eq] at h
    exact h
set_option maxHeartbeats 2000000 in
theorem H4_of_C (m : ℕ) (a b : ℝ) (h : H4C m a b) :
    let A : ℝ → ℝ := fun u => 1 / Real.sinh (u / 2)
    let R : ℕ → ℝ → ℝ := fun k u => Real.sqrt (A u ^ 2 + ((k : ℝ) / m) ^ 2)
    let Y : ℕ → ℝ → ℝ := fun k u => (m : ℝ) / 2 *
      ((Real.sqrt (1 + A u ^ 2) - R k u) * (1 + A u ^ 2 / (2 * (m : ℝ) * (A u ^ 2 + ((k : ℝ) / m) ^ 2))))
    let e : ℕ → ℝ → ℝ := fun k u => 2 / 25 / ((m : ℝ) * R k u)
    let V : ℕ → ℝ → ℝ := fun k u => (m : ℝ) * A u ^ 2 * (Real.sqrt (1 + A u ^ 2) - R k u) / (4 * R k u) + 2 / 25
    let c : ℝ → ℝ := fun y => ((b - a) * y - 1 + Real.exp (-((b - a) * y))) / 2
    let J : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Y 0 u ^ 2) -
      2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Y k u * e k u + e k u ^ 2)
    let K : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (c ((m : ℝ) / 2) - c (Y 0 u)) - 2 * ∑ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * (((b - a) - (b - a) * Real.exp (-((b - a) * (Y 0 u + e k u)))) / 2 * e k u)
    (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Y k b + e k b)) + 2 <
        ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → V k u ≤ Vm k ∧ lo k ≤ max 0 (Y k u - e k u)) ∧
      IntervalIntegrable J MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < K u := h
theorem aS (f : Nat → Bool) (n : Nat) (h1 : allR f n = true) (h2 : f n = true) : allR f (n + 1) = true := allR_succ f n h1 h2
namespace M121_127
set_option maxRecDepth 100000 in
def G : GD := { m1 := 121,m2 := 127,gc := [(0,145249953336295682,0,0,0),(145249953336295682,290499906672591364,0,1,0),(290499906672591364,435749860008887046,0,1,0),(435749860008887046,580999813345182728,0,1,0),(580999813345182728,726249766681478410,726249766681478410,0,3),(726249766681478410,1088153643234921088,361903876553442678,0,0),(1088153643234921088,1630401007488033792,542247364253112704,0,0),(1630401007488033792,2442860400959129088,812459393471095296,0,0),(2442860400959129088,3660183544518567424,1217323143559438336,0,0),(3660183544518567424,5484121636383529984,1823938091864962560,0,0),(5484121636383529984,8216962279853614080,2732840643470084096,0,0),(8216962279853614080,12311628659108614144,4094666379255000064,0,0),(12311628659108614144,18446744073709551616,6135115414600937472,0,1)],gm := [(0,145249953336295682,0,0,0),(145249953336295682,290499906672591364,0,1,0),(290499906672591364,435749860008887046,0,1,0),(435749860008887046,580999813345182728,0,1,0),(580999813345182728,726249766681478410,726249766681478410,0,3),(726249766681478410,888972063404110720,162722296722632310,0,0),(888972063404110720,1088153643234921088,199181579830810368,0,0),(1088153643234921088,1331963511599319552,243809868364398464,0,0),(1331963511599319552,1630401007488034048,298437495888714496,0,0),(1630401007488034048,1995705904905927424,365304897417893376,0,0),(1995705904905927424,2442860400959129088,447154496053201664,0,0),(2442860400959129088,2990203578545553408,547343177586424320,0,0),(2990203578545553408,3660183544518568448,669979965973015040,0,0),(3660183544518568448,4480278090657904640,820094546139336192,0,0),(4480278090657904640,5484121636383531008,1003843545725626368,0,0),(5484121636383531008,6712884672351564800,1228763035968033792,0,0),(6712884672351564800,8216962279853615104,1504077607502050304,0,0),(8216962279853615104,10058040977022326784,1841078697168711680,0,0),(10058040977022326784,12311628659108616192,2253587682086289408,0,0),(12311628659108616192,15070151392906594304,2758522733797978112,0,0),(15070151392906594304,18446744073709551616,3376592680802957312,0,1)],gf := [(0,145249953336295682,0,0,0),(145249953336295682,290499906672591364,0,1,0),(290499906672591364,435749860008887046,0,1,0),(435749860008887046,580999813345182728,0,1,0),(580999813345182728,726249766681478410,726249766681478410,0,3),(726249766681478410,787420738611388928,61170971929910518,0,0),(787420738611388928,853744053410816768,66323314799427840,0,0),(853744053410816768,925653685499450496,71909632088633728,0,0),(925653685499450496,1003620162337355264,77966476837904768,0,0),(1003620162337355264,1088153643234921472,84533480897566208,0,0),(1088153643234921472,1179807257486541568,91653614251620096,0,0),(1179807257486541568,1279180723670478592,99373466183937024,0,0),(1279180723670478592,1386924273797150208,107743550126671616,0,0),(1386924273797150208,1503742907982772480,116818634185622272,0,0),(1503742907982772480,1630401007488034816,126658099505262336,0,0),(1630401007488034816,1767727336306381824,137326328818347008,0,0),(1767727336306381824,1916620464028870912,148893127722489088,0,0),(1916620464028870912,2078054645469128192,161434181440257280,0,0),(2078054645469128192,2253086195520646144,175031550051517952,0,0),(2253086195520646144,2442860400959131136,189774205438484992,0,0),(2442860400959131136,2648619014416007680,205758613456876544,0,0),(2648619014416007680,2871708379558520320,223089365142512640,0,0),(2871708379558520320,3113588240642051584,241879861083531264,0,0),(3113588240642051584,3375841294078346752,262253053436295168,0,0),(3375841294078346752,3660183544518571520,284342250440224768,0,0),(3660183544518571520,3968475533214333952,308291988695762432,0,0),(3968475533214333952,4302734512127382528,334258978913048576,0,0),(4302734512127382528,4665147643447034880,362413131319652352,0,0),(4665147643447034880,5058086310883945472,392938667436910592,0,0),(5058086310883945472,5484121636383538176,426035325499592704,0,0),(5484121636383538176,5946041303789867008,461919667406328832,0,0),(5946041303789867008,6446867799542454272,500826495752587264,0,0),(6446867799542454272,6989878189760750592,543010390218296320,0,0),(6989878189760750592,7578625563123939328,588747373363188736,0,0),(7578625563123939328,8216962279853627392,638336716729688064,0,0),(8216962279853627392,8909065178924864512,692102899071237120,0,0),(8909065178924864512,9659462908444237824,750397729519373312,0,0),(9659462908444237824,10473065558026369024,813602649582131200,0,0),(10473065558026369024,11355196787062786048,882131229036417024,0,0),(11355196787062786048,12311628659108638720,956431872045852672,0,0),(12311628659108638720,13348619410319605760,1036990751210967040,0,0),(13348619410319605760,14472954399069894656,1124334988750288896,0,0),(14472954399069894656,15691990504697546752,1219036105627652096,0,0),(15691990504697546752,17013704265892147200,1321713761194600448,0,0),(17013704265892147200,18446744073709551616,1433039807817404416,0,1)],gd := [(0,145249953336295682,0,0,0),(145249953336295682,290499906672591364,0,1,0),(290499906672591364,435749860008887046,0,1,0),(435749860008887046,580999813345182728,0,1,0),(580999813345182728,726249766681478410,726249766681478410,0,3),(726249766681478410,888972063404110720,162722296722632310,0,0),(888972063404110720,1088153643234921088,199181579830810368,0,0),(1088153643234921088,1331963511599319552,243809868364398464,0,0),(1331963511599319552,1630401007488034048,298437495888714496,0,0),(1630401007488034048,1995705904905927424,365304897417893376,0,0),(1995705904905927424,2442860400959129088,447154496053201664,0,0),(2442860400959129088,2990203578545553408,547343177586424320,0,0),(2990203578545553408,3660183544518568448,669979965973015040,0,0),(3660183544518568448,4480278090657904640,820094546139336192,0,0),(4480278090657904640,5484121636383531008,1003843545725626368,0,0),(5484121636383531008,6712884672351564800,1228763035968033792,0,0),(6712884672351564800,8216962279853615104,1504077607502050304,0,0),(8216962279853615104,10058040977022326784,1841078697168711680,0,0),(10058040977022326784,12311628659108616192,2253587682086289408,0,0),(12311628659108616192,15070151392906594304,2758522733797978112,0,0),(15070151392906594304,18446744073709551616,3376592680802957312,0,1)],xf := false,UG := [(0,1,0,0,121),(447,1000,4157257380965673079,4157257384587553052,121),(447,500,8523045004414531737,8523045012198872976,121),(1341,1000,13316353100952102983,13316353102607765459,121),(447,250,18777616554840113231,18777616575007324805,121),(447,200,25180775248158290354,25180775249187190700,121),(1341,500,32847015027344387478,32847015032827467829,121),(3129,1000,42160878559430745915,42160878583034195137,121),(447,125,53589554194952367177,53589554281796904952,121),(4023,1000,67706310388793774126,67706310390758770725,121),(447,100,85219251139801649106,85219251145549773062,121),(4917,1000,107006834876820328264,107006834892370528119,121),(1341,250,134161938394114911474,134161938433535914758,121),(5811,1000,168046676134278499354,168046676228879650322,121),(3129,500,210360724573361478000,210360724789976616987,121),(1341,200,263226578897091557093,263226579373367999999,121),(29095,4069,329033181089713619648,329033182097811447672,121),(11379,1498,411291524187974418705,411291526257679409304,121),(31171,3876,514114412816674354449,514114412845370459170,121),(21772,2565,642642999203406348825,642642999259007224109,121),(15626,1749,803303794374482253097,803303794479871412790,121),(18320,1953,1004129738851298077619,1004129739047125490347,121),(15099,1580,1096451684819068824235,1096451685067806106192,121),(24208,2509,1148151959306046917322,1148151959587676061716,121),(34982,3609,1174002181760288102044,1174002182059258495563,121),(761,78,1211831227545403782170,1211831227870840014312,125),(32881,3364,1222767095457086751505,1222767095790416722682,126),(13589,1389,1228234415180111402528,1228234415517428849294,127),(30665,3133,1230968150338677609686,1230968150677999127436,127),(5267,538,1232335097053748994438,1232335097394075180938,127),(38005,3881,1233948477638233330228,1233948477979747511718,128)],BC := [(0,2,0,3620273645871410180,7236563997571429536,0,62967868925073959),(2,6,0,2327472605352908205,3809916652193155613,246326353931552763610,405017718028845740),(6,10,0,1371125018322283396,1723035009256282657,655792627591056985749,771863328782352955),(10,14,1,624209888484938980,684073154035357360,903841574751916300934,998292683837999567),(14,16,1,390480244993633616,398866751397835452,1026470518873397023827,1065599461147776975),(16,17,2,298586014842097580,298267642972837873,1059366509557655688416,1089836931261946781),(17,18,2,216351275232321337,212675510187448468,1071296388698963486730,1110714473279444617),(18,19,2,148434272935808552,142719753382002911,1080941391445699553737,1127932888950476672),(19,20,2,92460039746942976,85550755796520179,1088722172211348041812,1142109335368140149),(20,21,2,46403740695771341,38832610572703622,1094988288237373433271,1153765967400919007),(21,22,2,30755783251717582,22859570728176910,1100027744942521685675,1157766470128346405),(22,23,2,22977795952210821,14987299871084211,1101730364387894587698,1159740959351457664),(23,24,2,19332148197454391,11299501025133642,1102565207336878613047,1160666568852310652),(24,25,2,14222046626537104,6173739705891293,1102955276848971559189,1161953783890536102),(25,26,2,19943770169809659,9428665182865090,1139975556001958410000,1160037411263871579),(26,27,2,20931692747366267,9850731989642356,1149251791465296230796,1159675203738061254),(27,28,2,22228823037241269,10606455238478758,1158450620115879565014,1159236696962295178),(28,29,2,22058941036446067,10433920313703075,1158489255388706977785,1159279733362161412),(29,30,2,21857654485934604,10230751714878813,1158508510347309218066,1159330411759276746)],SA := [(0,119879975269382958),(1,116123272874574262),(5,55598547844884216),(8,18597069076676377),(9,11938048245599846),(12,2676886634480037),(13,1562611739730298),(14,900418308517745),(15,514246802705531),(16,292935367400437),(17,166869023389607),(18,95697225650561),(19,55765647962112),(20,33438452515973)],np := 2,RW := [(true,15,128,[(0,1,15,128,0,0)]),(true,11,64,[(0,1,11,64,1,0)]),(true,161,512,[(0,1,1,4,5,0),(1,4,161,512,5,1)]),(true,153,256,[(0,1,1,4,9,0),(1,4,153,256,8,1)]),(true,209,256,[(0,1,1,4,13,0),(1,4,209,256,12,1)]),(true,969,1024,[(0,1,1,2,14,0),(1,2,969,1024,13,1)]),(true,561,512,[(0,1,1,2,15,0),(1,2,561,512,14,1)]),(true,645,512,[(0,1,1,2,16,0),(1,2,645,512,15,1)]),(true,1473,1024,[(0,1,1,2,17,0),(1,2,1473,1024,15,1)]),(true,1669,1024,[(0,1,1,2,18,0),(1,2,1669,1024,16,1)]),(true,1733,1024,[(0,1,1,2,19,0),(1,2,1733,1024,17,1)]),(true,1769,1024,[(0,1,1,2,20,0),(1,2,1769,1024,17,1)]),(true,893,512,[(0,1,1,2,20,0),(1,2,893,512,17,2)]),(true,1815,1024,[(0,1,1,2,20,0),(1,2,1815,1024,17,2)]),(true,219,128,[(0,1,1,2,20,0),(1,2,219,128,18,2)]),(true,1739,1024,[(0,1,1,2,20,0),(1,2,1739,1024,18,2)]),(true,431,256,[(0,1,1,2,20,0),(1,2,431,256,18,2)]),(true,1725,1024,[(0,1,1,2,20,0),(1,2,1725,1024,18,2)]),(true,863,512,[(0,1,1,2,20,0),(1,2,863,512,18,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem nb : G.BC.length = 19 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 121 := rfl
theorem m2q : G.m2 = 127 := rfl
end M121_127
namespace M128_135
set_option maxRecDepth 100000 in
def G : GD := { m1 := 128,m2 := 135,gc := [(0,136642548694144826,0,0,0),(136642548694144826,273285097388289653,0,1,0),(273285097388289653,409927646082434480,0,1,0),(409927646082434480,546570194776579307,0,1,0),(546570194776579307,683212743470724133,683212743470724133,0,3),(683212743470724133,1031517092778151552,348304349307427419,0,0),(1031517092778151552,1557388270142949632,525871177364798080,0,0),(1557388270142949632,2351350492357272576,793962222214322944,0,0),(2351350492357272576,3550077552209446400,1198727059852173824,0,0),(3550077552209446400,5359920040702492672,1809842488493046272,0,0),(5359920040702492672,8092426832998175744,2732506792295683072,0,0),(8092426832998175744,12217975557494669312,4125548724496493568,0,0),(12217975557494669312,18446744073709551616,6228768516214882304,0,1)],gm := [(0,136642548694144826,0,0,0),(136642548694144826,273285097388289653,0,1,0),(273285097388289653,409927646082434480,0,1,0),(409927646082434480,546570194776579307,0,1,0),(546570194776579307,683212743470724133,683212743470724133,0,3),(683212743470724133,839491288158433664,156278544687709531,0,0),(839491288158433664,1031517092778151552,192025804619717888,0,0),(1031517092778151552,1267467009726347776,235949916948196224,0,0),(1267467009726347776,1557388270142949376,289921260416601600,0,0),(1557388270142949376,1913626315609206016,356238045466256640,0,0),(1913626315609206016,2351350492357272064,437724176748066048,0,0),(2351350492357272064,2889199993128578560,537849500771306496,0,0),(2889199993128578560,3550077552209445888,660877559080867328,0,0),(3550077552209445888,4362124690805554176,812047138596108288,0,0),(4362124690805554176,5359920040702491648,997795349896937472,0,0),(5359920040702491648,6585951773290289152,1226031732587797504,0,0),(6585951773290289152,8092426832998173696,1506475059707884544,0,0),(8092426832998173696,9943494016007936000,1851067183009762304,0,0),(9943494016007936000,12217975557494665216,2274481541486729216,0,0),(12217975557494665216,15012723543979042816,2794747986484377600,0,0),(15012723543979042816,18446744073709551616,3434020529730508800,0,1)],gf := [(0,136642548694144826,0,0,0),(136642548694144826,273285097388289653,0,1,0),(273285097388289653,409927646082434480,0,1,0),(409927646082434480,546570194776579307,0,1,0),(546570194776579307,683212743470724133,683212743470724133,0,3),(683212743470724133,741890914285373312,58678170814649179,0,0),(741890914285373312,805608697963011712,63717783677638400,0,0),(805608697963011712,874798924931994368,69190226968982656,0,0),(874798924931994368,949931599543516160,75132674611521792,0,0),(949931599543516160,1031517092778151552,81585493234635392,0,0),(1031517092778151552,1120109609160071808,88592516381920256,0,0),(1120109609160071808,1216310951429445120,96201342269373312,0,0),(1216310951429445120,1320774608546174208,104463657116729088,0,0),(1320774608546174208,1434210194794492928,113435586248318720,0,0),(1434210194794492928,1557388270142949632,123178075348456704,0,0),(1557388270142949632,1691145574604140288,133757304461190656,0,0),(1691145574604140288,1836390712150834688,145245137546694400,0,0),(1836390712150834688,1994110322798933760,157719610648099072,0,0),(1994110322798933760,2165375784783784704,171265461984850944,0,0),(2165375784783784704,2351350492357272576,185974707573487872,0,0),(2351350492357272576,2553297758643240960,201947266285968384,0,0),(2553297758643240960,2772589397234799616,219291638591558656,0,0),(2772589397234799616,3010715040827687424,238125643592887808,0,0),(3010715040827687424,3269292260190533120,258577219362845696,0,0),(3269292260190533120,3550077552209446912,280785292018913792,0,0),(3550077552209446912,3854978271647980032,304900719438533120,0,0),(3854978271647980032,4186065587674037248,331087316026057216,0,0),(4186065587674037248,4545588553166538752,359522965492501504,0,0),(4545588553166538752,4935989382373626880,390400829207088128,0,0),(4935989382373626880,5359920040702492672,423930658328865792,0,0),(5359920040702492672,5820260259334084608,460340218631591936,0,0),(5820260259334084608,6320137097034718208,499876837700633600,0,0),(6320137097034718208,6862946182046604288,542809085011886080,0,0),(6862946182046604288,7452374778351953920,589428596305349632,0,0),(7452374778351953920,8092426832998175744,640052054646221824,0,0),(8092426832998175744,8787450174628901888,695023341630726144,0,0),(8787450174628901888,9542166047978516480,754715873349614592,0,0),(9542166047978516480,10361701184955981824,819535136977465344,0,0),(10361701184955981824,11251622630174535680,889921445218553856,0,0),(11251622630174535680,12217975557494671360,966352927320135680,0,0),(12217975557494671360,13267324334465488896,1049348776970817536,0,0),(13267324334465488896,14406797113612320768,1139472779146831872,0,0),(14406797113612320768,15644134253476081664,1237337139863760896,0,0),(15644134253476081664,16987740898325075968,1343606644848994304,0,0),(16987740898325075968,18446744073709551616,1459003175384475648,0,1)],gd := [(0,136642548694144826,0,0,0),(136642548694144826,273285097388289653,0,1,0),(273285097388289653,409927646082434480,0,1,0),(409927646082434480,546570194776579307,0,1,0),(546570194776579307,683212743470724133,683212743470724133,0,3),(683212743470724133,839491288158433664,156278544687709531,0,0),(839491288158433664,1031517092778151552,192025804619717888,0,0),(1031517092778151552,1267467009726347776,235949916948196224,0,0),(1267467009726347776,1557388270142949376,289921260416601600,0,0),(1557388270142949376,1913626315609206016,356238045466256640,0,0),(1913626315609206016,2351350492357272064,437724176748066048,0,0),(2351350492357272064,2889199993128578560,537849500771306496,0,0),(2889199993128578560,3550077552209445888,660877559080867328,0,0),(3550077552209445888,4362124690805554176,812047138596108288,0,0),(4362124690805554176,5359920040702491648,997795349896937472,0,0),(5359920040702491648,6585951773290289152,1226031732587797504,0,0),(6585951773290289152,8092426832998173696,1506475059707884544,0,0),(8092426832998173696,9943494016007936000,1851067183009762304,0,0),(9943494016007936000,12217975557494665216,2274481541486729216,0,0),(12217975557494665216,15012723543979042816,2794747986484377600,0,0),(15012723543979042816,18446744073709551616,3434020529730508800,0,1)],xf := false,UG := [(0,1,0,0,128),(447,1000,4157257380965673079,4157257384587553052,128),(447,500,8523045004414531737,8523045012198872976,128),(1341,1000,13316353100952102983,13316353102607765459,128),(447,250,18777616554840113231,18777616575007324805,128),(447,200,25180775248158290354,25180775249187190700,128),(1341,500,32847015027344387478,32847015032827467829,128),(3129,1000,42160878559430745915,42160878583034195137,128),(447,125,53589554194952367177,53589554281796904952,128),(4023,1000,67706310388793774126,67706310390758770725,128),(447,100,85219251139801649106,85219251145549773062,128),(4917,1000,107006834876820328264,107006834892370528119,128),(1341,250,134161938394114911474,134161938433535914758,128),(5811,1000,168046676134278499354,168046676228879650322,128),(3129,500,210360724573361478000,210360724789976616987,128),(1341,200,263226578897091557093,263226579373367999999,128),(29095,4069,329033181089713619648,329033182097811447672,128),(11379,1498,411291524187974418705,411291526257679409304,128),(31171,3876,514114412816674354449,514114412845370459170,128),(21772,2565,642642999203406348825,642642999259007224109,128),(15626,1749,803303794374482253097,803303794479871412790,128),(18320,1953,1004129738851298077619,1004129739047125490347,128),(39255,4088,1122059026466602825265,1122059026731334836273,128),(7550,777,1188099557547549258478,1188099557856230595257,128),(32227,3298,1221119766640247713314,1221119766972381609257,128),(9874,1003,1266384108847646750690,1266384109213553384883,132),(29425,2983,1278961907744582751027,1278961908120210156876,134),(6428,651,1285250827858518864487,1285250828239061819209,135),(32393,3279,1288395220486987222175,1288395220870001710045,135),(17658,1787,1289967483038354220025,1289967483422607985568,135),(32094,3247,1291797743427286455072,1291797743812985757098,136)],BC := [(0,2,0,3618906312929094363,7234052298736241391,0,62891804700969732),(2,6,0,2327591837749571004,3810542581060408639,260516083659546910016,404491785784410302),(6,10,0,1373137758522293868,1726125585453951278,693569828424849867520,770747769045677457),(10,14,1,627963522604878295,688853733103341893,955907735996758560320,996700188678556552),(14,16,1,395050377375108411,404398980001735333,1085600770282122541440,1063798624139597854),(16,17,2,303416284215339862,304006045437398549,1120391747879044031744,1087971628058789304),(17,18,2,221490377566994042,218720076953160758,1133008852556722295872,1108765735035192402),(18,19,2,153847907760017548,149039365741120270,1143209459606520371200,1125909835451630312),(19,20,2,98111353267101724,92111478207050821,1151438455410369792064,1140021727154628952),(20,21,2,52254116849101558,45598358471336210,1158065533596693548864,1151624001810633431),(21,22,2,32707895871595070,25727500323326002,1163395290253433062272,1156600826355315778),(22,23,2,23338408730859312,16247880952410965,1165643395264069711872,1158979406278517897),(23,24,2,19012173733976352,11875397097473907,1166708936819993121472,1160077478197101261),(24,25,2,13386237071984630,6235584682254621,1167198818494006754816,1161494701947902721),(25,26,2,18390556012349670,8957937733519292,1204323807178896739698,1159808212852207595),(26,27,2,20692663696591794,10234373140725598,1222746267745507149846,1159025105537263020),(27,28,2,21798780595337550,10852653283508221,1231958173157777488927,1158647543927891765),(28,29,2,21620497860333469,10671698786693296,1232001322923787931407,1158692681991380439),(29,30,2,21412263282227644,10461582429406014,1232022820397818603995,1158745095261193597)],SA := [(0,119967887284281125),(1,116207513043691471),(5,55626528833622523),(8,18596761322304497),(9,11934333267464611),(12,2672086187059022),(13,1558611034788491),(14,897255189098678),(15,511826437333460),(16,291105535266289),(17,165473603583250),(18,94600835979089),(19,54866786864620),(20,32669705756477),(21,20275764464970)],np := 2,RW := [(true,115,1024,[(0,1,115,1024,0,0)]),(true,21,128,[(0,1,21,128,1,0)]),(true,309,1024,[(0,1,1,4,5,0),(1,4,309,1024,5,1)]),(true,147,256,[(0,1,1,4,9,0),(1,4,147,256,8,1)]),(true,805,1024,[(0,1,1,4,13,0),(1,4,805,1024,12,1)]),(true,935,1024,[(0,1,1,2,14,0),(1,2,935,1024,13,1)]),(true,271,256,[(0,1,1,2,15,0),(1,2,271,256,14,1)]),(true,1249,1024,[(0,1,1,2,16,0),(1,2,1249,1024,15,1)]),(true,715,512,[(0,1,1,2,17,0),(1,2,715,512,15,1)]),(true,203,128,[(0,1,1,2,18,0),(1,2,203,128,16,1)]),(true,107,64,[(0,1,1,2,19,0),(1,2,107,64,17,1)]),(true,1757,1024,[(0,1,1,2,20,0),(1,2,1757,1024,17,1)]),(true,889,512,[(0,1,1,2,20,0),(1,2,889,512,17,2)]),(true,1811,1024,[(0,1,1,2,20,0),(1,2,1811,1024,17,2)]),(true,219,128,[(0,1,1,2,20,0),(1,2,219,128,18,2)]),(true,1725,1024,[(0,1,1,2,20,0),(1,2,1725,1024,18,2)]),(true,107,64,[(0,1,1,2,20,0),(1,2,107,64,18,2)]),(true,1713,1024,[(0,1,1,2,20,0),(1,2,1713,1024,18,2)]),(true,857,512,[(0,1,1,2,21,0),(1,2,857,512,18,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem nb : G.BC.length = 19 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 128 := rfl
theorem m2q : G.m2 = 135 := rfl
end M128_135
namespace M136_144
set_option maxRecDepth 100000 in
def G : GD := { m1 := 136,m2 := 144,gc := [(0,128102389400760775,0,0,0),(128102389400760775,256204778801521550,0,1,0),(256204778801521550,384307168202282325,0,1,0),(384307168202282325,512409557603043100,0,1,0),(512409557603043100,640511947003803875,640511947003803875,0,3),(640511947003803875,974880302872321792,334368355868517917,0,0),(974880302872321792,1483799965596559616,508919662724237824,0,0),(1483799965596559616,2258392472816942080,774592507220382464,0,0),(2258392472816942080,3437347809362994688,1178955336546052608,0,0),(3437347809362994688,5231756705155426304,1794408895792431616,0,0),(5231756705155426304,7962906211405814784,2731149506250388480,0,0),(7962906211405814784,12119805813822066688,4156899602416251904,0,0),(12119805813822066688,18446744073709551616,6326938259887484928,0,1)],gm := [(0,128102389400760775,0,0,0),(128102389400760775,256204778801521550,0,1,0),(256204778801521550,384307168202282325,0,1,0),(384307168202282325,512409557603043100,0,1,0),(512409557603043100,640511947003803875,640511947003803875,0,3),(640511947003803875,790204075469374464,149692128465570589,0,0),(790204075469374464,974880302872321792,184676227402947328,0,0),(974880302872321792,1202716658179604224,227836355307282432,0,0),(1202716658179604224,1483799965596559872,281083307416955648,0,0),(1483799965596559872,1830574410798235904,346774445201676032,0,0),(1830574410798235904,2258392472816942080,427818062018706176,0,0),(2258392472816942080,2786194612570915328,527802139753973248,0,0),(2786194612570915328,3437347809362995200,651153196792079872,0,0),(3437347809362995200,4240680069232547840,803332259869552640,0,0),(4240680069232547840,5231756705155427328,991076635922879488,0,0),(5231756705155427328,6454454892866335744,1222698187710908416,0,0),(6454454892866335744,7962906211405816832,1508451318539481088,0,0),(7962906211405816832,9823893168999550976,1860986957593734144,0,0),(9823893168999550976,12119805813822068736,2295912644822517760,0,0),(12119805813822068736,14952289325405417472,2832483511583348736,0,0),(14952289325405417472,18446744073709551616,3494454748304134144,0,1)],gf := [(0,128102389400760775,0,0,0),(128102389400760775,256204778801521550,0,1,0),(256204778801521550,384307168202282325,0,1,0),(384307168202282325,512409557603043100,0,1,0),(512409557603043100,640511947003803875,640511947003803875,0,3),(640511947003803875,696645838157659776,56133891153855901,0,0),(696645838157659776,757699253062497536,61053414904837760,0,0),(757699253062497536,824103334356730752,66404081294233216,0,0),(824103334356730752,896327009631964288,72223675275233536,0,0),(896327009631964288,974880302872321280,78553293240356992,0,0),(974880302872321280,1060317936105332608,85437633233011328,0,0),(1060317936105332608,1153243246698273536,92925310592940928,0,0),(1153243246698273536,1254312447962829824,101069201264556288,0,0),(1254312447962829824,1364239263155324416,109926815192494592,0,0),(1364239263155324416,1483799965596558848,119560702441234432,0,0),(1483799965596558848,1613838860503225856,130038894906667008,0,0),(1613838860503225856,1755274247242097664,141435386738871808,0,0),(1755274247242097664,1909104904110811648,153830656868713984,0,0),(1909104904110811648,2076417141439013120,167312237328201472,0,0),(2076417141439013120,2258392472816939520,181975331377926400,0,0),(2258392472816939520,2456315958623583744,197923485806644224,0,0),(2456315958623583744,2671585280774161408,215269322150577664,0,0),(2671585280774161408,2905720612770286592,234135331996125184,0,0),(2905720612770286592,3160375354752474624,254654741982188032,0,0),(3160375354752474624,3437347809362990080,276972454610515456,0,0),(3437347809362990080,3738593880870819328,301246071507829248,0,0),(3738593880870819328,4066240887236538368,327647006365719040,0,0),(4066240887236538368,4422602582654123520,356361695417585152,0,0),(4422602582654123520,4810195496654826496,387592914000702976,0,0),(4810195496654826496,5231756705155417088,421561208500590592,0,0),(5231756705155417088,5690263158945116160,458506453789699072,0,0),(5690263158945116160,6188952706103748608,498689547158632448,0,0),(6188952706103748608,6731346956805721088,542394250701972480,0,0),(6731346956805721088,7321276151974857728,589929195169136640,0,0),(7321276151974857728,7962906211405797376,641630059430939648,0,0),(7962906211405797376,8660768152358416384,697861940952619008,0,0),(8660768152358416384,9419790086371430400,759021934013014016,0,0),(9419790086371430400,10245332020247965696,825541933876535296,0,0),(10245332020247965696,11143223706968209408,897891686720243712,0,0),(11143223706968209408,12119805813822033920,976582106853824512,0,0),(12119805813822033920,13181974698479724544,1062168884657690624,0,0),(13181974698479724544,14337231109197303808,1155256410717579264,0,0),(14337231109197303808,15593733153064060928,1256502043866757120,0,0),(15593733153064060928,16960353906339682304,1366620753275621376,0,0),(16960353906339682304,18446744073709551616,1486390167369869312,0,1)],gd := [(0,128102389400760775,0,0,0),(128102389400760775,256204778801521550,0,1,0),(256204778801521550,384307168202282325,0,1,0),(384307168202282325,512409557603043100,0,1,0),(512409557603043100,640511947003803875,640511947003803875,0,3),(640511947003803875,790204075469374464,149692128465570589,0,0),(790204075469374464,974880302872321792,184676227402947328,0,0),(974880302872321792,1202716658179604224,227836355307282432,0,0),(1202716658179604224,1483799965596559872,281083307416955648,0,0),(1483799965596559872,1830574410798235904,346774445201676032,0,0),(1830574410798235904,2258392472816942080,427818062018706176,0,0),(2258392472816942080,2786194612570915328,527802139753973248,0,0),(2786194612570915328,3437347809362995200,651153196792079872,0,0),(3437347809362995200,4240680069232547840,803332259869552640,0,0),(4240680069232547840,5231756705155427328,991076635922879488,0,0),(5231756705155427328,6454454892866335744,1222698187710908416,0,0),(6454454892866335744,7962906211405816832,1508451318539481088,0,0),(7962906211405816832,9823893168999550976,1860986957593734144,0,0),(9823893168999550976,12119805813822068736,2295912644822517760,0,0),(12119805813822068736,14952289325405417472,2832483511583348736,0,0),(14952289325405417472,18446744073709551616,3494454748304134144,0,1)],xf := false,UG := [(0,1,0,0,136),(447,1000,4157257380965673079,4157257384587553052,136),(447,500,8523045004414531737,8523045012198872976,136),(1341,1000,13316353100952102983,13316353102607765459,136),(447,250,18777616554840113231,18777616575007324805,136),(447,200,25180775248158290354,25180775249187190700,136),(1341,500,32847015027344387478,32847015032827467829,136),(3129,1000,42160878559430745915,42160878583034195137,136),(447,125,53589554194952367177,53589554281796904952,136),(4023,1000,67706310388793774126,67706310390758770725,136),(447,100,85219251139801649106,85219251145549773062,136),(4917,1000,107006834876820328264,107006834892370528119,136),(1341,250,134161938394114911474,134161938433535914758,136),(5811,1000,168046676134278499354,168046676228879650322,136),(3129,500,210360724573361478000,210360724789976616987,136),(1341,200,263226578897091557093,263226579373367999999,136),(29095,4069,329033181089713619648,329033182097811447672,136),(11379,1498,411291524187974418705,411291526257679409304,136),(31171,3876,514114412816674354449,514114412845370459170,136),(21772,2565,642642999203406348825,642642999259007224109,136),(15626,1749,803303794374482253097,803303794479871412790,136),(18320,1953,1004129738851298077619,1004129739047125490347,136),(30929,3204,1150899919259426758583,1150899919542870813133,136),(39341,4018,1233091341113376366621,1233091341454259107750,136),(21537,2185,1274186982900233218198,1274186983272153019601,136),(38392,3863,1327280434171887922281,1327280434586230874980,141),(39450,3961,1341436735113884088865,1341436735539985027492,143),(23699,2377,1348514819407068749696,1348514819839119588135,144),(19442,1949,1352053952080540717483,1352053952515584357629,144),(3173,318,1353823378351431604318,1353823378787975971807,144),(14183,1421,1355863876821255816781,1355863877259534502470,145)],BC := [(0,2,0,3617559354672476622,7231581793922609878,0,62813836154655806),(2,6,0,2327760544318990418,3811226358712147255,276734501632989932168,403951634935937078),(6,10,0,1375252427721953360,1729296785340268573,736747989301333472460,769599017986398030),(10,14,1,631865640040245255,693730299472886310,1015417732418720048756,995058902407221026),(14,16,1,399804511915678358,410044826364622368,1153184801169583439416,1061938920417578614),(16,18,1,221380151765601894,220577165201446231,1190141689632526376820,1107856778906835916),(18,19,2,159491224879234132,155497342710545949,1214379917056367025376,1123815542782124953),(19,20,2,104015537642151855,98826222246664719,1223121208652375487516,1137856737544688752),(20,21,2,58381486558615341,52535108361500084,1230160855316079495584,1149398324746770125),(21,22,2,34686283551894496,28514289280920494,1235822415752230591588,1155413627864195820),(22,23,2,23751622409607897,17453486600580045,1238720631110618196680,1158189640926337934),(23,24,2,18781904570518898,12434433842120992,1240044565972068620628,1159450605813300541),(24,25,2,12749106532558043,6389809403034102,1240642952895531536504,1160970306756047510),(25,26,2,18462159677264229,9539282297051390,1286999856360712573171,1159060862831012328),(26,27,2,20403849071082925,10565882390229601,1305446608934675788795,1158393385871465717),(27,28,2,21338331721910818,11063563932648572,1314670485163312117440,1158070998893082078),(28,29,2,21156230732186996,10878850372335286,1314717555898882181232,1158117076357056687),(29,30,2,20945624266267192,10666412791043925,1314740997762335325504,1158170070667176523)],SA := [(0,120066416489214461),(1,116302003987877766),(5,55659012120585457),(8,18597656951185514),(9,11931270845247724),(12,2667262594334945),(13,1554532686637027),(14,893996512102120),(15,509314268726787),(16,289199711146095),(17,164023337265902),(18,93470767458953),(19,53951727375964),(20,31897140945280),(21,19599609136269)],np := 2,RW := [(true,55,512,[(0,1,55,512,0,0)]),(true,161,1024,[(0,1,161,1024,1,0)]),(true,295,1024,[(0,1,1,4,5,0),(1,4,295,1024,5,1)]),(true,563,1024,[(0,1,1,4,9,0),(1,4,563,1024,8,1)]),(true,773,1024,[(0,1,1,4,13,0),(1,4,773,1024,12,1)]),(true,1049,1024,[(0,1,1,2,14,0),(1,2,1049,1024,13,1)]),(true,603,512,[(0,1,1,2,16,0),(1,2,603,512,15,1)]),(true,1383,1024,[(0,1,1,2,17,0),(1,2,1383,1024,15,1)]),(true,787,512,[(0,1,1,2,18,0),(1,2,787,512,16,1)]),(true,211,128,[(0,1,1,2,19,0),(1,2,211,128,17,1)]),(true,1743,1024,[(0,1,1,2,20,0),(1,2,1743,1024,17,1)]),(true,221,128,[(0,1,1,2,20,0),(1,2,221,128,18,2)]),(true,1805,1024,[(0,1,1,4,21,0),(1,4,1805,1024,18,2)]),(true,217,128,[(0,1,1,2,21,0),(1,2,217,128,18,2)]),(true,107,64,[(0,1,1,2,21,0),(1,2,107,64,18,2)]),(true,425,256,[(0,1,1,2,21,0),(1,2,425,256,18,2)]),(true,1701,1024,[(0,1,1,2,21,0),(1,2,1701,1024,18,2)]),(true,851,512,[(0,1,1,2,21,0),(1,2,851,512,18,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem nb : G.BC.length = 18 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 136 := rfl
theorem m2q : G.m2 = 144 := rfl
end M136_144
namespace M145_155
set_option maxRecDepth 100000 in
def G : GD := { m1 := 145,m2 := 155,gc := [(0,119011252088448720,0,0,0),(119011252088448720,238022504176897440,0,1,0),(238022504176897440,357033756265346160,0,1,0),(357033756265346160,476045008353794880,0,1,0),(476045008353794880,595056260442243600,595056260442243600,0,3),(595056260442243600,914067442478215168,319011182035971568,0,0),(914067442478215168,1404101334515345408,490033892037130240,0,0),(1404101334515345408,2156843648475927808,752742313960582400,0,0),(2156843648475927808,3313133040769224192,1156289392293296384,0,0),(3313133040769224192,5089312131453387776,1776179090684163584,0,0),(5089312131453387776,7817705372116616192,2728393240663228416,0,0),(7817705372116616192,12008797202180554752,4191091830063938560,0,0),(12008797202180554752,18446744073709551616,6437946871528996864,0,1)],gm := [(0,119011252088448720,0,0,0),(119011252088448720,238022504176897440,0,1,0),(238022504176897440,357033756265346160,0,1,0),(357033756265346160,476045008353794880,0,1,0),(476045008353794880,595056260442243600,595056260442243600,0,3),(595056260442243600,737510375596908032,142454115154664432,0,0),(737510375596908032,914067442478215168,176557066881307136,0,0),(914067442478215168,1132891572843884672,218824130365669504,0,0),(1132891572843884672,1404101334515345408,271209761671460736,0,0),(1404101334515345408,1740237640429029632,336136305913684224,0,0),(1740237640429029632,2156843648475927808,416606008046898176,0,0),(2156843648475927808,2673183487069086208,516339838593158400,0,0),(2673183487069086208,3313133040769224192,639949553700137984,0,0),(3313133040769224192,4106283986465849344,793150945696625152,0,0),(4106283986465849344,5089312131453387776,983028144987538432,0,0),(5089312131453387776,6307673326230633472,1218361194777245696,0,0),(6307673326230633472,7817705372116617216,1510032045885983744,0,0),(7817705372116617216,9689233117236158464,1871527745119541248,0,0),(9689233117236158464,12008797202180556800,2319564084944398336,0,0),(12008797202180556800,14883655754608949248,2874858552428392448,0,0),(14883655754608949248,18446744073709551616,3563088319100602368,0,1)],gf := [(0,119011252088448720,0,0,0),(119011252088448720,238022504176897440,0,1,0),(238022504176897440,357033756265346160,0,1,0),(357033756265346160,476045008353794880,0,1,0),(476045008353794880,595056260442243600,595056260442243600,0,3),(595056260442243600,648398603796126592,53342343353882992,0,0),(648398603796126592,706522689287078784,58124085490952192,0,0),(706522689287078784,769857164335288320,63334475048209536,0,0),(769857164335288320,838869101396331008,69011937061042688,0,0),(838869101396331008,914067442478215296,75198341081884288,0,0),(914067442478215296,996006752433615872,81939309955400576,0,0),(996006752433615872,1085291308706688896,89284556273073024,0,0),(1085291308706688896,1182579557695098880,97288248988409984,0,0),(1182579557695098880,1288588970591575296,106009412896476416,0,0),(1288588970591575296,1404101334515345664,115512363923770368,0,0),(1404101334515345664,1529968517953931776,125867183438586112,0,0),(1529968517953931776,1667118753033680896,137150235079749120,0,0),(1667118753033680896,1816563480948867840,149444727915186944,0,0),(1816563480948867840,1979404811032318720,162841330083450880,0,0),(1979404811032318720,2156843648475928832,177438837443610112,0,0),(2156843648475928832,2350188550640539648,193344902164610816,0,0),(2350188550640539648,2560865377267759104,210676826627219456,0,0),(2560865377267759104,2790427805761100288,229562428493341184,0,0),(2790427805761100288,3040568789083429888,250140983322329600,0,0),(3040568789083429888,3313133040769226240,272564251685796352,0,0),(3313133040769226240,3610130639124818432,296997598355592192,0,0),(3610130639124818432,3933751850943428608,323621211818610176,0,0),(3933751850943428608,4286383284055396352,352631433111967744,0,0),(4286383284055396352,4670625487833739264,384242203778342912,0,0),(4670625487833739264,5089312131453391872,418686643619652608,0,0),(5089312131453391872,5545530901337955328,456218769884563456,0,0),(5545530901337955328,6042646271906262016,497115370568306688,0,0),(6042646271906262016,6584324317546065920,541678045639803904,0,0),(6584324317546065920,7174559748795600896,590235431249534976,0,0),(7174559748795600896,7817705372116623360,643145623321022464,0,0),(7817705372116623360,8518504190515771392,700798818399148032,0,0),(8518504190515771392,9282124381746558976,763620191230787584,0,0),(9282124381746558976,10114197412045568000,832073030299009024,0,0),(10114197412045568000,11020859566480046080,906662154434478080,0,0),(11020859566480046080,12008797202180567040,987937635700520960,0,0),(12008797202180567040,13085296058187544576,1076498856006977536,0,0),(13085296058187544576,14258294985556697088,1172998927369152512,0,0),(14258294985556697088,15536444493966641152,1278149508409944064,0,0),(15536444493966641152,16929170546591965184,1392726052625324032,0,0),(16929170546591965184,18446744073709551616,1517573527117586432,0,1)],gd := [(0,119011252088448720,0,0,0),(119011252088448720,238022504176897440,0,1,0),(238022504176897440,357033756265346160,0,1,0),(357033756265346160,476045008353794880,0,1,0),(476045008353794880,595056260442243600,595056260442243600,0,3),(595056260442243600,737510375596908032,142454115154664432,0,0),(737510375596908032,914067442478215168,176557066881307136,0,0),(914067442478215168,1132891572843884672,218824130365669504,0,0),(1132891572843884672,1404101334515345408,271209761671460736,0,0),(1404101334515345408,1740237640429029632,336136305913684224,0,0),(1740237640429029632,2156843648475927808,416606008046898176,0,0),(2156843648475927808,2673183487069086208,516339838593158400,0,0),(2673183487069086208,3313133040769224192,639949553700137984,0,0),(3313133040769224192,4106283986465849344,793150945696625152,0,0),(4106283986465849344,5089312131453387776,983028144987538432,0,0),(5089312131453387776,6307673326230633472,1218361194777245696,0,0),(6307673326230633472,7817705372116617216,1510032045885983744,0,0),(7817705372116617216,9689233117236158464,1871527745119541248,0,0),(9689233117236158464,12008797202180556800,2319564084944398336,0,0),(12008797202180556800,14883655754608949248,2874858552428392448,0,0),(14883655754608949248,18446744073709551616,3563088319100602368,0,1)],xf := false,UG := [(0,1,0,0,145),(447,1000,4157257380965673079,4157257384587553052,145),(447,500,8523045004414531737,8523045012198872976,145),(1341,1000,13316353100952102983,13316353102607765459,145),(447,250,18777616554840113231,18777616575007324805,145),(447,200,25180775248158290354,25180775249187190700,145),(1341,500,32847015027344387478,32847015032827467829,145),(3129,1000,42160878559430745915,42160878583034195137,145),(447,125,53589554194952367177,53589554281796904952,145),(4023,1000,67706310388793774126,67706310390758770725,145),(447,100,85219251139801649106,85219251145549773062,145),(4917,1000,107006834876820328264,107006834892370528119,145),(1341,250,134161938394114911474,134161938433535914758,145),(5811,1000,168046676134278499354,168046676228879650322,145),(3129,500,210360724573361478000,210360724789976616987,145),(1341,200,263226578897091557093,263226579373367999999,145),(29095,4069,329033181089713619648,329033182097811447672,145),(11379,1498,411291524187974418705,411291526257679409304,145),(31171,3876,514114412816674354449,514114412845370459170,145),(21772,2565,642642999203406348825,642642999259007224109,145),(15626,1749,803303794374482253097,803303794479871412790,145),(18320,1953,1004129738851298077619,1004129739047125490347,145),(38133,3928,1182843836574692306982,1182843836879732228741,145),(4037,409,1282923635734931228594,1282923636113650912999,145),(19307,1941,1332963730623845344005,1332963731042886043088,145),(21570,2161,1356196646671792586539,1356196647110354485147,145),(19933,1985,1397728867292862406605,1397728867767598180032,151),(32062,3185,1415133608785911403506,1415133609276296449083,153),(33885,3362,1423835842994768840821,1423835843493087475033,154),(15319,1519,1428187080551158061358,1428187081053470939329,155),(17775,1762,1430362564435516475268,1430362564939833189057,155),(40517,4015,1432824396733483678162,1432824397240073482930,156)],BC := [(0,2,0,3616096124901758575,7228889396422198082,0,62738332514164598),(2,6,0,2327789839551129670,3811775484890788500,294975361378980398082,403431366670439788),(6,10,0,1377155858813598639,1732381087990080955,785310480287040167287,768500396416032040),(10,14,1,635490832158456823,698542365368685834,1082348643929008950310,993494810093731791),(14,16,1,404233785429130375,415630654456370956,1229196581757893900470,1060172248916172244),(16,18,1,226449225959175348,226828026308810184,1268589470846428481880,1105919526042390066),(18,19,2,164756439171921970,161897690327448629,1294425352716392557217,1121831148765262220),(19,20,2,109515152508324111,105480879486136105,1303742823549397854287,1135809280897588462),(20,21,2,64075994069103701,59407022554754773,1311246486108106718045,1147298110911618973),(21,22,2,36025025164287011,31047877358960954,1317281226358302979610,1154403611787089630),(22,23,2,23581293667240915,18472013872872085,1320942058437233788720,1157563071369231413),(23,24,2,18016766878701026,12860713766645972,1322549877139684681250,1158974528158646277),(24,25,2,15564544607288344,10389820433981740,1323263887884996284420,1159596391352933665),(25,26,2,11338614040544402,6168143287158648,1323577605936304019967,1160659362693448767),(26,27,2,17391340486998990,9436755131912577,1378903477099581551549,1158635290652051294),(27,28,2,18956071158505444,10173785734334303,1397393883703070687389,1158085020293172665),(28,29,2,19709961037960627,10531065638586527,1406639229645736945859,1157818841920820831),(29,30,2,20645527048488716,11083775212009477,1415829130236197580422,1157507861138992470),(30,31,2,20418138282565905,10854486528117237,1415856941664825500150,1157565061595630656)],SA := [(0,120202022633181864),(1,116432407863956615),(5,55708721788415736),(8,18604381193837377),(9,11931978526582915),(12,2663331105874293),(13,1550998369890686),(14,891075966732673),(15,507022151105852),(16,287448561362281),(17,162691923616708),(18,92438668758333),(19,53119836537509),(20,31194966229966),(21,18982423772929)],np := 2,RW := [(true,13,128,[(0,1,13,128,0,0)]),(true,153,1024,[(0,1,153,1024,1,0)]),(true,141,512,[(0,1,1,8,5,0),(1,8,141,512,5,1)]),(true,539,1024,[(0,1,1,4,9,0),(1,4,539,1024,8,1)]),(true,741,1024,[(0,1,1,4,13,0),(1,4,741,1024,12,1)]),(true,1009,1024,[(0,1,1,2,14,0),(1,2,1009,1024,13,1)]),(true,1163,1024,[(0,1,1,2,16,0),(1,2,1163,1024,15,1)]),(true,1337,1024,[(0,1,1,2,17,0),(1,2,1337,1024,16,1)]),(true,763,512,[(0,1,1,2,18,0),(1,2,763,512,16,1)]),(true,417,256,[(0,1,1,2,19,0),(1,2,417,256,17,1)]),(true,1733,1024,[(0,1,1,2,20,0),(1,2,1733,1024,17,1)]),(true,1763,1024,[(0,1,1,2,20,0),(1,2,1763,1024,18,2)]),(true,111,64,[(0,1,1,2,21,0),(1,2,111,64,18,2)]),(true,1805,1024,[(0,1,1,2,21,0),(1,2,1805,1024,18,2)]),(true,865,512,[(0,1,1,2,21,0),(1,2,865,512,18,2)]),(true,427,256,[(0,1,1,2,21,0),(1,2,427,256,18,2)]),(true,849,512,[(0,1,1,2,21,0),(1,2,849,512,18,2)]),(true,843,512,[(0,1,1,2,21,0),(1,2,843,512,18,2)]),(true,211,128,[(0,1,1,2,21,0),(1,2,211,128,18,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem nb : G.BC.length = 19 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 145 := rfl
theorem m2q : G.m2 = 155 := rfl
end M145_155
namespace M156_167
set_option maxRecDepth 100000 in
def G : GD := { m1 := 156,m2 := 167,gc := [(0,110459545351554201,0,0,0),(110459545351554201,220919090703108402,0,1,0),(220919090703108402,331378636054662603,0,1,0),(331378636054662603,441838181406216805,0,1,0),(441838181406216805,552297726757771006,552297726757771006,0,3),(552297726757771006,856330798589748224,304033071831977218,0,0),(856330798589748224,1327730318424740864,471399519834992640,0,0),(1327730318424740864,2058629447133572608,730899128708831744,0,0),(2058629447133572608,3191879511822488064,1133250064688915456,0,0),(3191879511822488064,4948969729437237248,1757090217614749184,0,0),(4948969729437237248,7673316393105811456,2724346663668574208,0,0),(7673316393105811456,11897382220481232896,4224065827375421440,0,0),(11897382220481232896,18446744073709551616,6549361853228318720,0,1)],gm := [(0,110459545351554201,0,0,0),(110459545351554201,220919090703108402,0,1,0),(220919090703108402,331378636054662603,0,1,0),(331378636054662603,441838181406216805,0,1,0),(441838181406216805,552297726757771006,552297726757771006,0,3),(552297726757771006,687713278491687040,135415551733916034,0,0),(687713278491687040,856330798589748352,168617520098061312,0,0),(856330798589748352,1066290937731574016,209960139141825664,0,0),(1066290937731574016,1327730318424741120,261439380693167104,0,0),(1327730318424741120,1653270918924423680,325540600499682560,0,0),(1653270918924423680,2058629447133573376,405358528209149696,0,0),(2058629447133573376,2563376124321226240,504746677187652864,0,0),(2563376124321226240,3191879511822489600,628503387501263360,0,0),(3191879511822489600,3974482995814728192,782603483992238592,0,0),(3974482995814728192,4948969729437240320,974486733622512128,0,0),(4948969729437240320,6162386757894641664,1213417028457401344,0,0),(6162386757894641664,7673316393105817600,1510929635211175936,0,0),(7673316393105817600,9554704497129381888,1881388104023564288,0,0),(9554704497129381888,11897382220481241088,2342677723351859200,0,0),(11897382220481241088,14814451220626427904,2917069000145186816,0,0),(14814451220626427904,18446744073709551616,3632292853083123712,0,1)],gf := [(0,110459545351554201,0,0,0),(110459545351554201,220919090703108402,0,1,0),(220919090703108402,331378636054662603,0,1,0),(331378636054662603,441838181406216805,0,1,0),(441838181406216805,552297726757771006,552297726757771006,0,3),(552297726757771006,602930032973976448,50632306216205442,0,0),(602930032973976448,658204093643565568,55274060669589120,0,0),(658204093643565568,718545445069655040,60341351426089472,0,0),(718545445069655040,784418634913477760,65873189843822720,0,0),(784418634913477760,856330798589748480,71912163676270720,0,0),(856330798589748480,934835563530741888,78504764940993408,0,0),(934835563530741888,1020537311376694912,85701747845953024,0,0),(1020537311376694912,1114095830905692416,93558519528997504,0,0),(1114095830905692416,1216231397524374016,102135566618681600,0,0),(1216231397524374016,1327730318424741632,111498920900367616,0,0),(1327730318424741632,1449450986097353216,121720667672611584,0,0),(1449450986097353216,1582330486804857600,132879500707504384,0,0),(1582330486804857600,1727391814892269568,145061328087411968,0,0),(1727391814892269568,1885751748474526720,158359933582257152,0,0),(1885751748474526720,2058629447133574400,172877698659047680,0,0),(2058629447133574400,2247355837815750400,188726390682176000,0,0),(2247355837815750400,2453383861188314624,206028023372564224,0,0),(2453383861188314624,2678299657338358272,224915796150043648,0,0),(2678299657338358272,2923834776929008640,245535119590650368,0,0),(2923834776929008640,3191879511822492160,268044734893483520,0,0),(3191879511822492160,3484497447798008320,292617935975516160,0,0),(3484497447798008320,3803941351400881152,319443903602872832,0,0),(3803941351400881152,4152670513230453248,348729161829572096,0,0),(4152670513230453248,4533369681186847232,380699167956393984,0,0),(4533369681186847232,4948969729437243392,415600048250396160,0,0),(4948969729437243392,5402670222225071104,453700492787827712,0,0),(5402670222225071104,5897964046233239552,495293824008168448,0,0),(5897964046233239552,6438664301137646592,540700254904407040,0,0),(6438664301137646592,7028933655372255232,590269354234608640,0,0),(7028933655372255232,7673316393105825792,644382737733570560,0,0),(7673316393105825792,8376773399149163520,703457006043337728,0,0),(8376773399149163520,9144720351129836544,767946951980673024,0,0),(9144720351129836544,9983069412963008512,838349061833171968,0,0),(9983069412963008512,10898274750602334208,915205337639325696,0,0),(10898274750602334208,11897382220481257472,999107469878923264,0,0),(11897382220481257472,12988083613179267072,1090701392698009600,0,0),(12988083613179267072,14178775869916712960,1190692256737445888,0,0),(14178775869916712960,15478625727765991424,1299849857849278464,0,0),(15478625727765991424,16897640291260669952,1419014563494678528,0,0),(16897640291260669952,18446744073709551616,1549103782448881664,0,1)],gd := [(0,110459545351554201,0,0,0),(110459545351554201,220919090703108402,0,1,0),(220919090703108402,331378636054662603,0,1,0),(331378636054662603,441838181406216805,0,1,0),(441838181406216805,552297726757771006,552297726757771006,0,3),(552297726757771006,687713278491687040,135415551733916034,0,0),(687713278491687040,856330798589748352,168617520098061312,0,0),(856330798589748352,1066290937731574016,209960139141825664,0,0),(1066290937731574016,1327730318424741120,261439380693167104,0,0),(1327730318424741120,1653270918924423680,325540600499682560,0,0),(1653270918924423680,2058629447133573376,405358528209149696,0,0),(2058629447133573376,2563376124321226240,504746677187652864,0,0),(2563376124321226240,3191879511822489600,628503387501263360,0,0),(3191879511822489600,3974482995814728192,782603483992238592,0,0),(3974482995814728192,4948969729437240320,974486733622512128,0,0),(4948969729437240320,6162386757894641664,1213417028457401344,0,0),(6162386757894641664,7673316393105817600,1510929635211175936,0,0),(7673316393105817600,9554704497129381888,1881388104023564288,0,0),(9554704497129381888,11897382220481241088,2342677723351859200,0,0),(11897382220481241088,14814451220626427904,2917069000145186816,0,0),(14814451220626427904,18446744073709551616,3632292853083123712,0,1)],xf := false,UG := [(0,1,0,0,156),(447,1000,4157257380965673079,4157257384587553052,156),(447,500,8523045004414531737,8523045012198872976,156),(1341,1000,13316353100952102983,13316353102607765459,156),(447,250,18777616554840113231,18777616575007324805,156),(447,200,25180775248158290354,25180775249187190700,156),(1341,500,32847015027344387478,32847015032827467829,156),(3129,1000,42160878559430745915,42160878583034195137,156),(447,125,53589554194952367177,53589554281796904952,156),(4023,1000,67706310388793774126,67706310390758770725,156),(447,100,85219251139801649106,85219251145549773062,156),(4917,1000,107006834876820328264,107006834892370528119,156),(1341,250,134161938394114911474,134161938433535914758,156),(5811,1000,168046676134278499354,168046676228879650322,156),(3129,500,210360724573361478000,210360724789976616987,156),(1341,200,263226578897091557093,263226579373367999999,156),(29095,4069,329033181089713619648,329033182097811447672,156),(11379,1498,411291524187974418705,411291526257679409304,156),(31171,3876,514114412816674354449,514114412845370459170,156),(21772,2565,642642999203406348825,642642999259007224109,156),(15626,1749,803303794374482253097,803303794479871412790,156),(18320,1953,1004129738851298077619,1004129739047125490347,156),(22700,2323,1221221711802404115280,1221221712134611958227,156),(34527,3466,1342793121198544271693,1342793121625781732157,156),(33256,3309,1403578924886876778325,1403578925366840156365,156),(13793,1367,1431800803670315649754,1431800804175959627307,156),(38854,3827,1477344797650440618480,1477344798199149381033,162),(40681,3997,1496140999923638744909,1496141000490708128478,165),(7011,688,1505539614011863964530,1505539614588243555362,166),(34587,3392,1510238675709747036335,1510238676290813908490,167),(16187,1587,1512588192134514516517,1512588192717933129979,167),(1255,123,1515240827439348087247,1515240828025428345259,168)],BC := [(0,2,0,3614770337432965597,7226466403475115060,0,62654339693329836),(2,6,0,2328078850794818676,3812608202301474486,317279478489941715618,402846995210414696),(6,10,0,1379553842590988372,1735803720529292893,844690547960840018568,767250502305585951),(10,14,1,639819494767259728,703737883612946107,1164188804396062231878,991706372471736020),(14,16,1,409512474282204207,421648844185666739,1322140427588791986240,1058137934936320199),(16,18,1,232524287455266178,233575320163210609,1364511950579027061474,1103669521669858093),(18,19,2,171042601232801289,168794687820505083,1392301373694601434324,1119530199486212064),(19,20,2,116120618600773936,112674270625038420,1402323371033365680978,1133422114638857165),(20,21,2,70965190846442429,66864924854219353,1410394411720499152194,1144834333530203872),(21,22,2,38071870678426898,33654434542204341,1416885459753980668296,1153150362282104490),(22,23,2,24122828646135052,19554784959142026,1421519524531960610406,1156692149865124656),(23,24,2,17997378386076534,13380754396342312,1423464670303913238846,1158245192641405073),(24,25,2,15319507850828029,10684414931340531,1424311727213546120118,1158923855942201921),(25,26,2,11170888683343681,6540605109997827,1424680713931063489602,1159967336073124522),(26,27,2,16349923841021594,9242007420352500,1480063812390342286272,1158229094140257961),(27,28,2,18692922843121349,10489150134811218,1507708876622259964042,1157435673239299187),(28,29,2,19311073061378459,10759404545854038,1516963252813294652598,1157214261491123958),(29,30,2,20107985506577086,11219828462701829,1526159762795268891581,1156948583878187619),(30,31,2,19889065238210551,10999166635568101,1526188716469843194870,1157003634763073497)],SA := [(0,120330448271987938),(1,116555760396628915),(5,55753832671215207),(8,18608629201287955),(9,11930734458390450),(12,2658472634427235),(13,1546739436674934),(15,504284392599405),(16,285350219589150),(17,161094897250342),(18,91209120600370),(19,52146174567411),(20,30394340039593),(21,18298654545361)],np := 2,RW := [(true,49,512,[(0,1,49,512,0,0)]),(true,145,1024,[(0,1,145,1024,1,0)]),(true,133,512,[(0,1,1,8,5,0),(1,8,133,512,5,1)]),(true,255,512,[(0,1,1,4,9,0),(1,4,255,512,8,1)]),(true,703,1024,[(0,1,1,4,13,0),(1,4,703,1024,12,1)]),(true,961,1024,[(0,1,1,4,15,0),(1,4,961,1024,13,1)]),(true,555,512,[(0,1,1,2,16,0),(1,2,555,512,15,1)]),(true,5,4,[(0,1,1,2,17,0),(1,2,5,4,16,1)]),(true,1465,1024,[(0,1,1,2,18,0),(1,2,1465,1024,16,1)]),(true,409,256,[(0,1,1,2,19,0),(1,2,409,256,17,1)]),(true,107,64,[(0,1,1,2,20,0),(1,2,107,64,18,1)]),(true,1747,1024,[(0,1,1,2,21,0),(1,2,1747,1024,18,2)]),(true,881,512,[(0,1,1,2,21,0),(1,2,881,512,18,2)]),(true,7,4,[(0,1,1,2,21,0),(1,2,7,4,18,2)]),(true,1723,1024,[(0,1,1,2,21,0),(1,2,1723,1024,18,2)]),(true,423,256,[(0,1,1,2,21,0),(1,2,423,256,19,2)]),(true,841,512,[(0,1,1,2,21,0),(1,2,841,512,19,2)]),(true,209,128,[(0,1,1,2,21,0),(1,2,209,128,19,2)]),(true,1673,1024,[(0,1,1,2,21,0),(1,2,1673,1024,19,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem nb : G.BC.length = 19 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 156 := rfl
theorem m2q : G.m2 = 167 := rfl
end M156_167
namespace M168_181
set_option maxRecDepth 100000 in
def G : GD := { m1 := 168,m2 := 181,gc := [(0,101915713114417412,0,0,0),(101915713114417412,203831426228834824,0,1,0),(203831426228834824,305747139343252236,0,1,0),(305747139343252236,407662852457669648,0,1,0),(407662852457669648,509578565572087061,509578565572087061,0,3),(509578565572087061,798086056569450496,288507490997363435,0,0),(798086056569450496,1249937490945096960,451851434375646464,0,0),(1249937490945096960,1957613115039013632,707675624093916672,0,0),(1957613115039013632,3065952606378042368,1108339491339028736,0,0),(3065952606378042368,4801799350618354688,1735846744240312320,0,0),(4801799350618354688,7520428383541625856,2718629032923271168,0,0),(7520428383541625856,11778260385806282752,4257832002264656896,0,0),(11778260385806282752,18446744073709551616,6668483687903268864,0,1)],gm := [(0,101915713114417412,0,0,0),(101915713114417412,203831426228834824,0,1,0),(203831426228834824,305747139343252236,0,1,0),(305747139343252236,407662852457669648,0,1,0),(407662852457669648,509578565572087061,509578565572087061,0,3),(509578565572087061,637720587647712640,128142022075625579,0,0),(637720587647712640,798086056569450368,160365468921737728,0,0),(798086056569450368,998778095027461504,200692038458011136,0,0),(998778095027461504,1249937490945096704,251159395917635200,0,0),(1249937490945096704,1564255102358013184,314317611412916480,0,0),(1564255102358013184,1957613115039012864,393358012680999680,0,0),(1957613115039012864,2449887555038739968,492274439999727104,0,0),(2449887555038739968,3065952606378039808,616065051339299840,0,0),(3065952606378039808,3836937481160295424,770984874782255616,0,0),(3836937481160295424,4801799350618350592,964861869458055168,0,0),(4801799350618350592,6009291815884959744,1207492465266609152,0,0),(6009291815884959744,7520428383541617664,1511136567656657920,0,0),(7520428383541617664,9411565423146211328,1891137039604593664,0,0),(9411565423146211328,11778260385806268416,2366694962660057088,0,0),(11778260385806268416,14740100236106926080,2961839850300657664,0,0),(14740100236106926080,18446744073709551616,3706643837602625536,0,1)],gf := [(0,101915713114417412,0,0,0),(101915713114417412,203831426228834824,0,1,0),(203831426228834824,305747139343252236,0,1,0),(305747139343252236,407662852457669648,0,1,0),(407662852457669648,509578565572087061,509578565572087061,0,3),(509578565572087061,557415275765810304,47836710193723243,0,0),(557415275765810304,609742659227137024,52327383461326720,0,0),(609742659227137024,666982278106029056,57239618878892032,0,0),(666982278106029056,729595268717766016,62612990611736960,0,0),(729595268717766016,798086056569450368,68490787851684352,0,0),(798086056569450368,873006420134788352,74920363565337984,0,0),(873006420134788352,954959936115907328,81953515981118976,0,0),(954959936115907328,1044606842004320000,89646905888412672,0,0),(1044606842004320000,1142669355115013504,98062513110693504,0,0),(1142669355115013504,1249937490945096704,107268135830083200,0,0),(1249937490945096704,1367275427731120384,117337936786023680,0,0),(1367275427731120384,1495628468479495424,128353040748375040,0,0),(1495628468479495424,1636030656557821696,140402188078326272,0,0),(1636030656557821696,1789613106200186112,153582449642364416,0,0),(1789613106200186112,1957613115039012864,168000008838826752,0,0),(1957613115039012864,2141384132076238592,183771017037225728,0,0),(2141384132076238592,2342406661398220800,201022529321982208,0,0),(2342406661398220800,2562300189477361152,219893528079140352,0,0),(2562300189477361152,2802836232149688320,240536042672327168,0,0),(2802836232149688320,3065952606378040320,263116374228352000,0,0),(3065952606378040320,3353769041777635328,287816435399595008,0,0),(3353769041777635328,3668604257674294272,314835215896658944,0,0),(3668604257674294272,4012994643272250368,344390385597956096,0,0),(4012994643272250368,4389714691423534592,376720048151284224,0,0),(4389714691423534592,4801799350618351616,412084659194817024,0,0),(4801799350618351616,5252568475269540864,450769124651189248,0,0),(5252568475269540864,5745653571268562944,493085095999022080,0,0),(5745653571268562944,6285027052281714688,539373481013151744,0,0),(6285027052281714688,6875034242482455552,590007190200740864,0,0),(6875034242482455552,7520428383541618688,645394141059163136,0,0),(7520428383541618688,8226408927900365824,705980544358747136,0,0),(8226408927900365824,8998663426825827328,772254498925461504,0,0),(8998663426825827328,9843413350709798912,844749923883971584,0,0),(9843413350709798912,10767464210749984768,924050860040185856,0,0),(10767464210749984768,11778260385806270464,1010796175056285696,0,0),(11778260385806270464,12883945096130531328,1105684710324260864,0,0),(12883945096130531328,14093426007132960768,1209480911002429440,0,0),(14093426007132960768,15416446991704827904,1323020984571867136,0,0),(15416446991704827904,16863666629232449536,1447219637527621632,0,0),(16863666629232449536,18446744073709551616,1583077444477102080,0,1)],gd := [(0,101915713114417412,0,0,0),(101915713114417412,203831426228834824,0,1,0),(203831426228834824,305747139343252236,0,1,0),(305747139343252236,407662852457669648,0,1,0),(407662852457669648,509578565572087061,509578565572087061,0,3),(509578565572087061,637720587647712640,128142022075625579,0,0),(637720587647712640,798086056569450368,160365468921737728,0,0),(798086056569450368,998778095027461504,200692038458011136,0,0),(998778095027461504,1249937490945096704,251159395917635200,0,0),(1249937490945096704,1564255102358013184,314317611412916480,0,0),(1564255102358013184,1957613115039012864,393358012680999680,0,0),(1957613115039012864,2449887555038739968,492274439999727104,0,0),(2449887555038739968,3065952606378039808,616065051339299840,0,0),(3065952606378039808,3836937481160295424,770984874782255616,0,0),(3836937481160295424,4801799350618350592,964861869458055168,0,0),(4801799350618350592,6009291815884959744,1207492465266609152,0,0),(6009291815884959744,7520428383541617664,1511136567656657920,0,0),(7520428383541617664,9411565423146211328,1891137039604593664,0,0),(9411565423146211328,11778260385806268416,2366694962660057088,0,0),(11778260385806268416,14740100236106926080,2961839850300657664,0,0),(14740100236106926080,18446744073709551616,3706643837602625536,0,1)],xf := false,UG := [(0,1,0,0,168),(447,1000,4157257380965673079,4157257384587553052,168),(447,500,8523045004414531737,8523045012198872976,168),(1341,1000,13316353100952102983,13316353102607765459,168),(447,250,18777616554840113231,18777616575007324805,168),(447,200,25180775248158290354,25180775249187190700,168),(1341,500,32847015027344387478,32847015032827467829,168),(3129,1000,42160878559430745915,42160878583034195137,168),(447,125,53589554194952367177,53589554281796904952,168),(4023,1000,67706310388793774126,67706310390758770725,168),(447,100,85219251139801649106,85219251145549773062,168),(4917,1000,107006834876820328264,107006834892370528119,168),(1341,250,134161938394114911474,134161938433535914758,168),(5811,1000,168046676134278499354,168046676228879650322,168),(3129,500,210360724573361478000,210360724789976616987,168),(1341,200,263226578897091557093,263226579373367999999,168),(29095,4069,329033181089713619648,329033182097811447672,168),(11379,1498,411291524187974418705,411291526257679409304,168),(31171,3876,514114412816674354449,514114412845370459170,168),(21772,2565,642642999203406348825,642642999259007224109,168),(15626,1749,803303794374482253097,803303794479871412790,168),(18320,1953,1004129738851298077619,1004129739047125490347,168),(737,75,1255162142991814784959,1255162143349172303403,168),(6899,688,1387841132457555055669,1387841132923529612187,168),(37559,3707,1462141191973789133982,1462141192507898298735,168),(3411,335,1499291039052437662615,1499291039622617828434,168),(29276,2851,1565631954129517773920,1565631954767475290671,175),(12613,1225,1587427736224146099436,1587427736885319803547,178),(11640,1129,1598325553827483729092,1598325554500442427681,180),(18529,1796,1603774513516209323560,1603774514195104928753,181),(3932,381,1606499275407389519258,1606499276089264985223,181),(5419,525,1607861280076756782283,1607861280760124536831,181),(21381,2071,1609545145191955556470,1609545145877170813247,182)],BC := [(0,2,0,3613420717706079486,7223992556627984345,0,62576817817171505),(2,6,0,2328239393394313592,3813288511099175359,341606700518921661684,402309846593884751),(6,10,0,1381652757703019857,1738976203205337959,909456711230600705088,766107743879644868),(10,14,1,643692196186413958,708606079294386089,1253452313221117074912,990076013450057370),(14,16,1,414246054487538388,427300326543938330,1423514786524718810580,1056287583056713411),(16,18,1,237973681909879502,239921108760941649,1469135121736895792592,1101627083973788067),(18,19,2,176687842546699215,175280901832788828,1499055282930480707040,1117440924008456157),(19,20,2,122048925757352423,119441487808870220,1509845711166806748168,1131256869649038257),(20,21,2,77141976127176239,73881714431757921,1518535594269262240644,1142602307930948462),(21,22,2,40257913580719450,36688138783746393,1525524339687594584688,1151915276557634397),(22,23,2,25976017723586866,22246539692515620,1531138920828538536312,1155544215510439124),(23,24,2,19024519131335679,15254255849490719,1533291501477319200456,1157303929744045790),(24,25,2,15793069176077025,12006335986327985,1534327394159995187508,1158121918389080032),(25,26,2,10346214577781710,6572561487438815,1534807076468921109204,1159491271135109716),(26,27,2,15620298715340669,9277083755781640,1599591032979117755412,1157727398648659238),(27,28,2,17541880006381202,10227914054399502,1627275805038014885866,1157068461223505424),(28,29,2,18891282445917529,10969870374587656,1645690180093335112590,1156615677567207241),(29,30,2,19546431921165286,11332263099386016,1654897790451914622209,1156395318501017971),(30,31,2,19447247046427054,11231863687539939,1654930073250164664297,1156420367355597069),(31,32,2,19324232862948016,11107963854849179,1654946169413245890889,1156451279700583699)],SA := [(0,120492332204628268),(1,116711568879322718),(5,55815174996746709),(8,18618903835657778),(9,11933582236712554),(12,2654797920688755),(13,1543259732043098),(15,501898633613107),(16,283500140115990),(17,159682221603473),(18,90124751397355),(19,51292651298796),(20,29696112076477),(21,17703430700030)],np := 2,RW := [(true,93,1024,[(0,1,93,1024,0,0)]),(true,17,128,[(0,1,17,128,1,0)]),(true,63,256,[(0,1,1,8,5,0),(1,8,63,256,5,1)]),(true,121,256,[(0,1,1,4,9,0),(1,4,121,256,8,1)]),(true,167,256,[(0,1,1,4,13,0),(1,4,167,256,12,1)]),(true,229,256,[(0,1,1,4,15,0),(1,4,229,256,13,1)]),(true,1061,1024,[(0,1,1,2,16,0),(1,2,1061,1024,15,1)]),(true,613,512,[(0,1,1,2,17,0),(1,2,613,512,16,1)]),(true,1407,1024,[(0,1,1,2,18,0),(1,2,1407,1024,16,1)]),(true,1603,1024,[(0,1,1,2,19,0),(1,2,1603,1024,17,1)]),(true,1683,1024,[(0,1,1,2,20,0),(1,2,1683,1024,18,1)]),(true,1725,1024,[(0,1,1,2,21,0),(1,2,1725,1024,18,2)]),(true,1745,1024,[(0,1,1,2,21,0),(1,2,1745,1024,18,2)]),(true,1787,1024,[(0,1,1,2,21,0),(1,2,1787,1024,18,2)]),(true,1713,1024,[(0,1,1,2,21,0),(1,2,1713,1024,19,2)]),(true,421,256,[(0,1,1,2,21,0),(1,2,421,256,19,2)]),(true,1665,1024,[(0,1,1,2,21,0),(1,2,1665,1024,19,2)]),(true,207,128,[(0,1,1,2,21,0),(1,2,207,128,19,2)]),(true,207,128,[(0,1,1,2,21,0),(1,2,207,128,19,2)]),(true,1657,1024,[(0,1,1,2,21,0),(1,2,1657,1024,19,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem nb : G.BC.length = 20 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 168 := rfl
theorem m2q : G.m2 = 181 := rfl
end M168_181
namespace M182_200
set_option maxRecDepth 100000 in
def G : GD := { m1 := 182,m2 := 200,gc := [(0,92233720368547758,0,0,0),(92233720368547758,184467440737095516,0,1,0),(184467440737095516,276701161105643274,0,1,0),(276701161105643274,368934881474191032,0,1,0),(368934881474191032,461168601842738790,461168601842738790,0,3),(461168601842738790,731336468133873664,270167866291134874,0,0),(731336468133873664,1159777633354398464,428441165220524800,0,0),(1159777633354398464,1839213846755563520,679436213401165056,0,0),(1839213846755563520,2916686334356758528,1077472487601195008,0,0),(2916686334356758528,4625377950492385280,1708691616135626752,0,0),(4625377950492385280,7335077801439135744,2709699850946750464,0,0),(7335077801439135744,11632209719734935552,4297131918295799808,0,0),(11632209719734935552,18446744073709551616,6814534353974616064,0,1)],gm := [(0,92233720368547758,0,0,0),(92233720368547758,184467440737095516,0,1,0),(184467440737095516,276701161105643274,0,1,0),(276701161105643274,368934881474191032,0,1,0),(368934881474191032,461168601842738790,461168601842738790,0,3),(461168601842738790,580749013331839616,119580411489100826,0,0),(580749013331839616,731336468133873664,150587454802034048,0,0),(731336468133873664,920971051769852416,189634583635978752,0,0),(920971051769852416,1159777633354398464,238806581584546048,0,0),(1159777633354398464,1460506447237671936,300728813883273472,0,0),(1460506447237671936,1839213846755563264,378707399517891328,0,0),(1839213846755563264,2316119576531331584,476905729775768320,0,0),(2316119576531331584,2916686334356758528,600566757825426944,0,0),(2916686334356758528,3672979262048209408,756292927691450880,0,0),(3672979262048209408,4625377950492385280,952398688444175872,0,0),(4625377950492385280,5824732365347161088,1199354414854775808,0,0),(5824732365347161088,7335077801439133696,1510345436091972608,0,0),(7335077801439133696,9237053821263155200,1901976019824021504,0,0),(9237053821263155200,11632209719734933504,2395155898471778304,0,0),(11632209719734933504,14648426390287353856,3016216670552420352,0,0),(14648426390287353856,18446744073709551616,3798317683422197760,0,1)],gf := [(0,92233720368547758,0,0,0),(92233720368547758,184467440737095516,0,1,0),(184467440737095516,276701161105643274,0,1,0),(276701161105643274,368934881474191032,0,1,0),(368934881474191032,461168601842738790,461168601842738790,0,3),(461168601842738790,505721282872186304,44552681029447514,0,0),(505721282872186304,554578119429525824,48856836557339520,0,0),(554578119429525824,608154928349574656,53576808920048832,0,0),(608154928349574656,666907697794370048,58752769444795392,0,0),(666907697794370048,731336468133873536,64428770339503488,0,0),(731336468133873536,801989587751678976,70653119617805440,0,0),(801989587751678976,879468379996566144,77478792244887168,0,0),(879468379996566144,964432260999968640,84963881003402496,0,0),(964432260999968640,1057604351916714880,93172090916746240,0,0),(1057604351916714880,1159777633354397696,102173281437682816,0,0),(1159777633354397696,1271821694371253760,112044061016856064,0,0),(1271821694371253760,1394690133482761984,122868439111508224,0,0),(1394690133482761984,1529428674666370560,134738541183608576,0,0),(1529428674666370560,1677184067439050240,147755392772679680,0,0),(1677184067439050240,1839213846755562240,162029779316512000,0,0),(1839213846755562240,2016897035793193984,177683189037631744,0,0),(2016897035793193984,2211745882713553920,194848846920359936,0,0),(2211745882713553920,2425418731292115968,213672848578562048,0,0),(2425418731292115968,2659734134956465152,234315403664349184,0,0),(2659734134956465152,2916686334356755968,256952199400290816,0,0),(2916686334356755968,3198462230196814336,281775895840058368,0,0),(3198462230196814336,3507459995780359680,308997765583545344,0,0),(3507459995780359680,3846309487682320384,338849491901960704,0,0),(3846309487682320384,4217894628258919424,371585140576599040,0,0),(4217894628258919424,4625377950492380160,407483322233460736,0,0),(4625377950492380160,5072227514069561344,446849563577181184,0,0),(5072227514069561344,5562246421775228928,490018907705667584,0,0),(5562246421775228928,6099605187411756032,537358765636527104,0,0),(6099605187411756032,6688877230726163456,589272043314407424,0,0),(6688877230726163456,7335077801439125504,646200570712962048,0,0),(7335077801439125504,8043706663655417856,708628862216292352,0,0),(8043706663655417856,8820794903939578880,777088240284161024,0,0),(8820794903939578880,9672956261436782592,852161357497203712,0,0),(9672956261436782592,10607443416905680896,934487155468898304,0,0),(10607443416905680896,11632209719734917120,1024766302829236224,0,0),(11632209719734917120,12755976878297272320,1123767158562355200,0,0),(12755976878297272320,13988309189748916224,1232332311451643904,0,0),(13988309189748916224,15339694941037969408,1351385751289053184,0,0),(15339694941037969408,16821635673920184320,1481940732882214912,0,0),(16821635673920184320,18446744073709551616,1625108399789367296,0,1)],gd := [(0,92233720368547758,0,0,0),(92233720368547758,184467440737095516,0,1,0),(184467440737095516,276701161105643274,0,1,0),(276701161105643274,368934881474191032,0,1,0),(368934881474191032,461168601842738790,461168601842738790,0,3),(461168601842738790,580749013331839616,119580411489100826,0,0),(580749013331839616,731336468133873664,150587454802034048,0,0),(731336468133873664,920971051769852416,189634583635978752,0,0),(920971051769852416,1159777633354398464,238806581584546048,0,0),(1159777633354398464,1460506447237671936,300728813883273472,0,0),(1460506447237671936,1839213846755563264,378707399517891328,0,0),(1839213846755563264,2316119576531331584,476905729775768320,0,0),(2316119576531331584,2916686334356758528,600566757825426944,0,0),(2916686334356758528,3672979262048209408,756292927691450880,0,0),(3672979262048209408,4625377950492385280,952398688444175872,0,0),(4625377950492385280,5824732365347161088,1199354414854775808,0,0),(5824732365347161088,7335077801439133696,1510345436091972608,0,0),(7335077801439133696,9237053821263155200,1901976019824021504,0,0),(9237053821263155200,11632209719734933504,2395155898471778304,0,0),(11632209719734933504,14648426390287353856,3016216670552420352,0,0),(14648426390287353856,18446744073709551616,3798317683422197760,0,1)],xf := false,UG := [(0,1,0,0,182),(447,1000,4157257380965673079,4157257384587553052,182),(447,500,8523045004414531737,8523045012198872976,182),(1341,1000,13316353100952102983,13316353102607765459,182),(447,250,18777616554840113231,18777616575007324805,182),(447,200,25180775248158290354,25180775249187190700,182),(1341,500,32847015027344387478,32847015032827467829,182),(3129,1000,42160878559430745915,42160878583034195137,182),(447,125,53589554194952367177,53589554281796904952,182),(4023,1000,67706310388793774126,67706310390758770725,182),(447,100,85219251139801649106,85219251145549773062,182),(4917,1000,107006834876820328264,107006834892370528119,182),(1341,250,134161938394114911474,134161938433535914758,182),(5811,1000,168046676134278499354,168046676228879650322,182),(3129,500,210360724573361478000,210360724789976616987,182),(1341,200,263226578897091557093,263226579373367999999,182),(29095,4069,329033181089713619648,329033182097811447672,182),(11379,1498,411291524187974418705,411291526257679409304,182),(31171,3876,514114412816674354449,514114412845370459170,182),(21772,2565,642642999203406348825,642642999259007224109,182),(15626,1749,803303794374482253097,803303794479871412790,182),(18320,1953,1004129738851298077619,1004129739047125490347,182),(737,75,1255162142991814784959,1255162143349172303403,182),(28375,2811,1434878758044708954487,1434878758553200094066,182),(41482,4055,1535520169430143260399,1535520170036800108130,182),(2903,282,1585840765212323220183,1585840765871790614403,182),(31569,3038,1664696256820477100184,1664696257567771850105,190),(38716,3711,1699509524742381288749,1699509525530438329718,195),(30565,2924,1716916161183770064500,1716916161992668175769,198),(3275,313,1725619726961464938504,1725619727780899236323,199),(17995,1719,1729971196331998236867,1729971197156729122631,200),(36229,3460,1732147025370557878213,1732147026197944408711,200),(31285,2987,1734669452153332132590,1734669452983803357460,201)],BC := [(0,2,0,3611836041561274898,7221072711475953737,0,62503091553586656),(2,6,0,2328134907509561434,3813725352454554607,369977074259332059975,401804704792358684),(6,10,0,1383365188989157008,1742024084508904402,984986924072276155940,765049055854950928),(10,14,0,642606326507432135,708484564237157354,1357551297631685811928,989819700961478881),(14,16,1,418400695482653474,432907812898880660,1541737428110374205529,1054596014329345583),(16,18,1,242750290572002562,246231884381943778,1591146523783532180647,1099772608093658348),(18,19,2,181662272663515694,181739166373531877,1623551548869265223390,1115539633191545192),(19,20,2,127256346679795742,126179320866711452,1635238120188904967463,1129293956857907779),(20,21,2,82543448293497426,80863145023276698,1644649696487081261432,1140587753096887507),(21,22,2,45811430283354971,43873404438124345,1652218855928889959984,1149859853096887940),(22,23,2,27077940333565610,25026944349731906,1658299727002444928311,1154603673801365677),(23,24,2,18399385938324723,16316364741786284,1661354749478357329578,1156800900175637780),(24,25,2,14448705002283708,12356806307120205,1662755102296860491010,1157800697808127139),(25,26,2,8675076920309478,6611465469977070,1663389017406162210983,1159252543943906142),(26,27,2,13286074558974952,8560010197264327,1737462046439069608860,1157663481152967506),(27,28,2,16095675292517396,9932183254569570,1783589517807107747295,1156708860732751905),(28,29,2,17769322651076136,10817335377311942,1811228646746475005346,1156146137890577272),(29,30,2,18216121441656238,11011667612483813,1820474910190533618228,1155987708726750348),(30,31,2,18790473460863355,11340486292403447,1829672219572264069400,1155797623752698784),(31,32,2,18631969472588027,11180881141371830,1829696725571272191900,1155837446853407720)],SA := [(0,120731309215451585),(1,116942036345697688),(5,55912129499218942),(8,18641074560742338),(9,11944069006309254),(12,2652860497075605),(13,1540813371342546),(14,882264337263133),(15,499892710470844),(16,281896206240860),(17,158441817255626),(18,89171624586410),(19,50545666930669),(20,29086608490763),(21,17181826609261),(22,10571399184983)],np := 2,RW := [(true,87,1024,[(0,1,87,1024,0,0)]),(true,129,1024,[(0,1,129,1024,1,0)]),(true,119,512,[(0,1,1,8,5,0),(1,8,119,512,5,1)]),(true,229,512,[(0,1,1,4,9,0),(1,4,229,512,8,1)]),(true,317,512,[(0,1,1,4,13,0),(1,4,317,512,12,1)]),(true,873,1024,[(0,1,1,4,15,0),(1,4,873,1024,14,1)]),(true,507,512,[(0,1,1,2,16,0),(1,2,507,512,15,1)]),(true,147,128,[(0,1,1,2,17,0),(1,2,147,128,16,1)]),(true,677,512,[(0,1,1,2,18,0),(1,2,677,512,17,1)]),(true,1549,1024,[(0,1,1,2,19,0),(1,2,1549,1024,17,1)]),(true,13,8,[(0,1,1,2,20,0),(1,2,13,8,18,1)]),(true,215,128,[(0,1,1,2,21,0),(1,2,215,128,18,2)]),(true,1747,1024,[(0,1,1,2,21,0),(1,2,1747,1024,19,2)]),(true,897,512,[(0,1,1,4,22,0),(1,4,897,512,19,2)]),(true,861,512,[(0,1,1,2,22,0),(1,2,861,512,19,2)]),(true,839,512,[(0,1,1,2,22,0),(1,2,839,512,19,2)]),(true,1653,1024,[(0,1,1,2,22,0),(1,2,1653,1024,19,2)]),(true,1645,1024,[(0,1,1,2,22,0),(1,2,1645,1024,19,2)]),(true,1637,1024,[(0,1,1,2,22,0),(1,2,1637,1024,19,2)]),(true,819,512,[(0,1,1,2,22,0),(1,2,819,512,19,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem nb : G.BC.length = 20 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 182 := rfl
theorem m2q : G.m2 = 200 := rfl
end M182_200
namespace M201_224
set_option maxRecDepth 100000 in
def G : GD := { m1 := 201,m2 := 224,gc := [(0,82351536043346212,0,0,0),(82351536043346212,164703072086692425,0,1,0),(164703072086692425,247054608130038637,0,1,0),(247054608130038637,329406144173384850,0,1,0),(329406144173384850,411757680216731062,411757680216731062,0,3),(411757680216731062,662294975441403904,250537295224672842,0,0),(662294975441403904,1065273716968805376,402978741527401472,0,0),(1065273716968805376,1713448137377475328,648174420408669952,0,0),(1713448137377475328,2756009533245916160,1042561395868440832,0,0),(2756009533245916160,4432925853809517568,1676916320563601408,0,0),(4432925853809517568,7130175490441389056,2697249636631871488,0,0),(7130175490441389056,11468588512664002560,4338413022222613504,0,0),(11468588512664002560,18446744073709551616,6978155561045549056,0,1)],gm := [(0,82351536043346212,0,0,0),(82351536043346212,164703072086692425,0,1,0),(164703072086692425,247054608130038637,0,1,0),(247054608130038637,329406144173384850,0,1,0),(329406144173384850,411757680216731062,411757680216731062,0,3),(411757680216731062,522211683809304768,110454003592573706,0,0),(522211683809304768,662294975441403776,140083291632099008,0,0),(662294975441403776,839955612052343936,177660636610940160,0,0),(839955612052343936,1065273716968805120,225318104916461184,0,0),(1065273716968805120,1351033406743659264,285759689774854144,0,0),(1351033406743659264,1713448137377474560,362414730633815296,0,0),(1713448137377474560,2173080624674284032,459632487296809472,0,0),(2173080624674284032,2756009533245915136,582928908571631104,0,0),(2756009533245915136,3495309129858375680,739299596612460544,0,0),(3495309129858375680,4432925853809515520,937616723951139840,0,0),(4432925853809515520,5622058277337274368,1189132423527758848,0,0),(5622058277337274368,7130175490441385984,1508117213104111616,0,0),(7130175490441385984,9042845167476574208,1912669677035188224,0,0),(9042845167476574208,11468588512663996416,2425743345187422208,0,0),(11468588512663996416,14545037544805367808,3076449032141371392,0,0),(14545037544805367808,18446744073709551616,3901706528904183808,0,1)],gf := [(0,82351536043346212,0,0,0),(82351536043346212,164703072086692425,0,1,0),(164703072086692425,247054608130038637,0,1,0),(247054608130038637,329406144173384850,0,1,0),(329406144173384850,411757680216731062,411757680216731062,0,3),(411757680216731062,452817975657122752,41060295440391690,0,0),(452817975657122752,497972785766347904,45154810109225152,0,0),(497972785766347904,547630413752980096,49657627986632192,0,0),(547630413752980096,602239878642635008,54609464889654912,0,0),(602239878642635008,662294975441403776,60055096798768768,0,0),(662294975441403776,728338740177005568,66043764735601792,0,0),(728338740177005568,800968360191887744,72629620014882176,0,0),(800968360191887744,880840574088600320,79872213896712576,0,0),(880840574088600320,968677610155359616,87837036066759296,0,0),(968677610155359616,1065273716968804608,96596106813444992,0,0),(1065273716968804608,1171502345225599232,106228628256794624,0,0),(1171502345225599232,1288324045743136512,116821700517537280,0,0),(1288324045743136512,1416795155045409280,128471109302272768,0,0),(1416795155045409280,1558077347071699712,141282192026290432,0,0),(1558077347071699712,1713448137377473536,155370790305773824,0,0),(1713448137377473536,1884312434809585408,170864297432111872,0,0),(1884312434809585408,2072215245109470720,187902810299885312,0,0),(2072215245109470720,2278855641314086144,206640396204615424,0,0),(2278855641314086144,2506102127279103488,227246485965017344,0,0),(2506102127279103488,2756009533245912576,249907405966809088,0,0),(2756009533245912576,3030837596227152896,274828062981240320,0,0),(3030837596227152896,3333071393220155904,302233796993003008,0,0),(3333071393220155904,3665443812011475456,332372418791319552,0,0),(3665443812011475456,4030960262760197120,365516450748721664,0,0),(4030960262760197120,4432925853809511424,401965591049314304,0,0),(4432925853809511424,4874975277458301952,442049423648790528,0,0),(4874975277458301952,5361105675928790016,486130398470488064,0,0),(5361105675928790016,5895712784714060800,534607108785270784,0,0),(5895712784714060800,6483630680124375040,587917895410314240,0,0),(6483630680124375040,7130175490441375744,646544810317000704,0,0),(7130175490441375744,7841193465929441280,711017975488065536,0,0),(7841193465929441280,8623113842367508480,781920376438067200,0,0),(8623113842367508480,9483006976109119488,859893133741611008,0,0),(9483006976109119488,10428648276345184256,945641300236064768,0,0),(10428648276345184256,11468588512663975936,1039940236318791680,0,0),(11468588512663975936,12612231133650190336,1143642620986214400,0,0),(12612231133650190336,13869917295660824576,1257686162010634240,0,0),(13869917295660824576,15253019370633345024,1383102074972520448,0,0),(15253019370633345024,16774043778451480576,1521024407818135552,0,0),(16774043778451480576,18446744073709551616,1672700295258071040,0,1)],gd := [(0,82351536043346212,0,0,0),(82351536043346212,164703072086692425,0,1,0),(164703072086692425,247054608130038637,0,1,0),(247054608130038637,329406144173384850,0,1,0),(329406144173384850,411757680216731062,411757680216731062,0,3),(411757680216731062,522211683809304768,110454003592573706,0,0),(522211683809304768,662294975441403776,140083291632099008,0,0),(662294975441403776,839955612052343936,177660636610940160,0,0),(839955612052343936,1065273716968805120,225318104916461184,0,0),(1065273716968805120,1351033406743659264,285759689774854144,0,0),(1351033406743659264,1713448137377474560,362414730633815296,0,0),(1713448137377474560,2173080624674284032,459632487296809472,0,0),(2173080624674284032,2756009533245915136,582928908571631104,0,0),(2756009533245915136,3495309129858375680,739299596612460544,0,0),(3495309129858375680,4432925853809515520,937616723951139840,0,0),(4432925853809515520,5622058277337274368,1189132423527758848,0,0),(5622058277337274368,7130175490441385984,1508117213104111616,0,0),(7130175490441385984,9042845167476574208,1912669677035188224,0,0),(9042845167476574208,11468588512663996416,2425743345187422208,0,0),(11468588512663996416,14545037544805367808,3076449032141371392,0,0),(14545037544805367808,18446744073709551616,3901706528904183808,0,1)],xf := false,UG := [(0,1,0,0,201),(447,1000,4157257380965673079,4157257384587553052,201),(447,500,8523045004414531737,8523045012198872976,201),(1341,1000,13316353100952102983,13316353102607765459,201),(447,250,18777616554840113231,18777616575007324805,201),(447,200,25180775248158290354,25180775249187190700,201),(1341,500,32847015027344387478,32847015032827467829,201),(3129,1000,42160878559430745915,42160878583034195137,201),(447,125,53589554194952367177,53589554281796904952,201),(4023,1000,67706310388793774126,67706310390758770725,201),(447,100,85219251139801649106,85219251145549773062,201),(4917,1000,107006834876820328264,107006834892370528119,201),(1341,250,134161938394114911474,134161938433535914758,201),(5811,1000,168046676134278499354,168046676228879650322,201),(3129,500,210360724573361478000,210360724789976616987,201),(1341,200,263226578897091557093,263226579373367999999,201),(29095,4069,329033181089713619648,329033182097811447672,201),(11379,1498,411291524187974418705,411291526257679409304,201),(31171,3876,514114412816674354449,514114412845370459170,201),(21772,2565,642642999203406348825,642642999259007224109,201),(15626,1749,803303794374482253097,803303794479871412790,201),(18320,1953,1004129738851298077619,1004129739047125490347,201),(737,75,1255162142991814784959,1255162143349172303403,201),(30579,3004,1497296567644534717796,1497296568212744139895,201),(4255,411,1632891786741673211826,1632891787452795870965,201),(22423,2149,1700689440233780204015,1700689441023240258120,201),(37873,3617,1732166888110747530278,1732166888938158319477,201),(21439,2034,1793405451172941791794,1793405452077079065042,210),(22795,2152,1840792853177243287449,1840792854143394701825,217),(36473,3435,1864486531655292493737,1864486532653320687298,221),(43469,4089,1876333371396173680802,1876333372410358512987,223),(27986,2631,1882256802639779944628,1882256803662097770195,224),(15524,1459,1885218510971533403815,1885218511997931390999,224),(38626,3629,1888557521163968051863,1888557522194976931890,225)],BC := [(0,2,0,3610264943904488748,7218193310864156426,0,62415966633370043),(2,6,0,2328268574730762711,3814462827731370940,408491880762556656304,401202034465012672),(6,10,0,1385672169411586426,1745617376549637265,1087524576884403624903,763769685305550640),(10,14,0,647104571814168000,714305466008164821,1498873096154360136226,987938773603281107),(14,16,1,423659630909889938,439331960321362738,1702233098933557512151,1052528758317743189),(16,18,1,248824495122613215,253470298061557743,1756785707250466795207,1097487989395680793),(18,19,2,187957353813730034,189130057640924638,1792564112358212557611,1113202716446042745),(19,20,2,133883378547114642,133910692431789970,1805467261850873263305,1126868655625604182),(20,21,2,89466601407167318,88903203076565056,1815858588153128226829,1138083562725285137),(21,22,2,52989990155518060,52185324589464229,1824215701042801037965,1147287464661466546),(22,23,2,28862358245913268,27991179093515911,1830929593968420446379,1153381093771557835),(23,24,2,18341025331592253,17444449286013443,1835285882766305282449,1156045135137925166),(24,25,2,13670399671748971,12773150569831113,1837164310323938703883,1157226634887413480),(25,26,2,11618615591181390,10722812733857132,1837991816292911860419,1157745529465315177),(26,27,2,7796394712736015,6930506787149517,1838354114159871297067,1158705776668242993),(27,28,2,11647520192741905,8198266208247840,1921367005888284284505,1157336258048553437),(28,29,2,14946256770276436,9777041344689397,1985938329788511387170,1156222494533957877),(29,30,2,16754358565764358,10703992642202322,2022803056272193767364,1155614880304272087),(30,31,2,17615212902624336,11149444605271813,2041236466704044973815,1155324372565228582),(31,32,2,18035305370004404,11367824782133110,2050453428098678662416,1155182304584004965),(32,33,2,17858474437613478,11189839601641450,2050484996593040925456,1155226716901518095)],SA := [(0,121007461115333404),(1,117206314466101341),(5,56021840889001022),(9,11955606529205138),(12,2650390213106172),(13,1537791991481643),(14,879374348548009),(15,497419849392588),(16,279905088224345),(17,156891608212447),(18,87978665734107),(19,49619019647755),(20,28346347739297),(21,16566642558429),(22,10038964720161)],np := 2,RW := [(true,5,64,[(0,1,5,64,0,0)]),(true,119,1024,[(0,1,119,1024,1,0)]),(true,221,1024,[(0,1,1,8,5,0),(1,8,221,1024,5,1)]),(true,427,1024,[(0,1,1,8,9,0),(1,8,427,1024,9,1)]),(true,37,64,[(0,1,1,4,13,0),(1,4,37,64,12,1)]),(true,409,512,[(0,1,1,4,15,0),(1,4,409,512,14,1)]),(true,953,1024,[(0,1,1,2,16,0),(1,2,953,1024,15,1)]),(true,1109,1024,[(0,1,1,2,17,0),(1,2,1109,1024,16,1)]),(true,641,512,[(0,1,1,2,18,0),(1,2,641,512,17,1)]),(true,23,16,[(0,1,1,2,19,0),(1,2,23,16,17,1)]),(true,1629,1024,[(0,1,1,2,20,0),(1,2,1629,1024,18,1)]),(true,1703,1024,[(0,1,1,2,21,0),(1,2,1703,1024,19,1)]),(true,217,128,[(0,1,1,2,22,0),(1,2,217,128,19,2)]),(true,1751,1024,[(0,1,1,2,22,0),(1,2,1751,1024,19,2)]),(true,893,512,[(0,1,1,2,22,0),(1,2,893,512,19,2)]),(true,215,128,[(0,1,1,2,22,0),(1,2,215,128,19,2)]),(true,833,512,[(0,1,1,2,22,0),(1,2,833,512,20,2)]),(true,409,256,[(0,1,1,2,22,0),(1,2,409,256,20,2)]),(true,1621,1024,[(0,1,1,2,22,0),(1,2,1621,1024,20,2)]),(true,807,512,[(0,1,1,2,22,0),(1,2,807,512,20,2)]),(true,101,64,[(0,1,1,2,22,0),(1,2,101,64,20,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem nb : G.BC.length = 21 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 201 := rfl
theorem m2q : G.m2 = 224 := rfl
end M201_224
namespace M225_254
set_option maxRecDepth 100000 in
def G : GD := { m1 := 225,m2 := 254,gc := [(0,72624976668147841,0,0,0),(72624976668147841,145249953336295682,0,1,0),(145249953336295682,217874930004443523,0,1,0),(217874930004443523,290499906672591364,0,1,0),(290499906672591364,363124883340739205,363124883340739205,0,3),(363124883340739205,593319981137776768,230195097797037563,0,0),(593319981137776768,969442239206187392,376122258068410624,0,0),(969442239206187392,1583998997227212032,614556758021024640,0,0),(1583998997227212032,2588140604716493312,1004141607489281280,0,0),(2588140604716493312,4228835877742296576,1640695273025803264,0,0),(4228835877742296576,6909614125403895808,2680778247661599232,0,0),(6909614125403895808,11289813258837106688,4380199133433210880,0,0),(11289813258837106688,18446744073709551616,7156930814872444928,0,1)],gm := [(0,72624976668147841,0,0,0),(72624976668147841,145249953336295682,0,1,0),(145249953336295682,217874930004443523,0,1,0),(217874930004443523,290499906672591364,0,1,0),(290499906672591364,363124883340739205,363124883340739205,0,3),(363124883340739205,464165109561656704,101040226220917499,0,0),(464165109561656704,593319981137776768,129154871576120064,0,0),(593319981137776768,758412454459958656,165092473322181888,0,0),(758412454459958656,969442239206187136,211029784746228480,0,0),(969442239206187136,1239191484304303616,269749245098116480,0,0),(1239191484304303616,1583998997227211264,344807512922907648,0,0),(1583998997227211264,2024749891357930496,440750894130719232,0,0),(2024749891357930496,2588140604716491776,563390713358561280,0,0),(2588140604716491776,3308295912681744384,720155307965252608,0,0),(3308295912681744384,4228835877742293504,920539965060549120,0,0),(4228835877742293504,5405517932156261376,1176682054413967872,0,0),(5405517932156261376,6909614125403888640,1504096193247627264,0,0),(6909614125403888640,8832228097509308416,1922613972105419776,0,0),(8832228097509308416,11289813258837094400,2457585161327785984,0,0),(11289813258837094400,14431226414471518208,3141413155634423808,0,0),(14431226414471518208,18446744073709551616,4015517659238033408,0,1)],gf := [(0,72624976668147841,0,0,0),(72624976668147841,145249953336295682,0,1,0),(145249953336295682,217874930004443523,0,1,0),(217874930004443523,290499906672591364,0,1,0),(290499906672591364,363124883340739205,363124883340739205,0,3),(363124883340739205,400592305338793024,37467421998053819,0,0),(400592305338793024,441925636217189184,41333330878396160,0,0),(441925636217189184,487523762546556544,45598126329367360,0,0),(487523762546556544,537826728229771968,50302965683215424,0,0),(537826728229771968,593319981137777024,55493252908005056,0,0),(593319981137777024,654539057915577088,61219076777800064,0,0),(654539057915577088,722074752169059200,67535694253482112,0,0),(722074752169059200,796578815908122240,74504063739063040,0,0),(796578815908122240,878770249267795712,82191433359673472,0,0),(878770249267795712,969442239206188032,90671989938392320,0,0),(969442239206188032,1069469814141043584,100027574934855552,0,0),(1069469814141043584,1179818288395843328,110348474254799744,0,0),(1179818288395843328,1301552577948423680,121734289552580352,0,0),(1301552577948423680,1435847477383582720,134294899435159040,0,0),(1435847477383582720,1583998997227213568,148151519843630848,0,0),(1583998997227213568,1747436871072714752,163437873845501184,0,0),(1747436871072714752,1927738353199469312,180301482126754560,0,0),(1927738353199469312,2126643439837068544,198905086637599232,0,0),(2126643439837068544,2346071660967814656,219428221130746112,0,0),(2346071660967814656,2588140604716496896,242068943748682240,0,0),(2588140604716496896,2855186353096726016,267045748380229120,0,0),(2855186353096726016,3149786026328642048,294599673231916032,0,0),(3149786026328642048,3474782653291518464,324996626962876416,0,0),(3474782653291518464,3833312608123131904,358529954831613440,0,0),(3833312608123131904,4228835877742304256,395523269619172352,0,0),(4228835877742304256,4665169452390795264,436333574648491008,0,0),(4665169452390795264,5146524161429391360,481354709038596096,0,0),(5146524161429391360,5677545309871358976,531021148441967616,0,0),(5677545309871358976,6263357507815426048,585812197944067072,0,0),(6263357507815426048,6909614125403909120,646256617588483072,0,0),(6909614125403909120,7622551850570201088,712937725166291968,0,0),(7622551850570201088,8409050876084155392,786499025513954304,0,0),(8409050876084155392,9276701296729403392,867650420645248000,0,0),(9276701296729403392,10233876357377359872,957175060647956480,0,0),(10233876357377359872,11289813258837135360,1055936901459775488,0,0),(11289813258837135360,12454702301296805888,1164889042459670528,0,0),(12454702301296805888,13739785225633175552,1285082924336369664,0,0),(13739785225633175552,15157463701631098880,1417678475997923328,0,0),(15157463701631098880,16721419010076028928,1563955308444930048,0,0),(16721419010076028928,18446744073709551616,1725325063633522688,0,1)],gd := [(0,72624976668147841,0,0,0),(72624976668147841,145249953336295682,0,1,0),(145249953336295682,217874930004443523,0,1,0),(217874930004443523,290499906672591364,0,1,0),(290499906672591364,363124883340739205,363124883340739205,0,3),(363124883340739205,464165109561656704,101040226220917499,0,0),(464165109561656704,593319981137776768,129154871576120064,0,0),(593319981137776768,758412454459958656,165092473322181888,0,0),(758412454459958656,969442239206187136,211029784746228480,0,0),(969442239206187136,1239191484304303616,269749245098116480,0,0),(1239191484304303616,1583998997227211264,344807512922907648,0,0),(1583998997227211264,2024749891357930496,440750894130719232,0,0),(2024749891357930496,2588140604716491776,563390713358561280,0,0),(2588140604716491776,3308295912681744384,720155307965252608,0,0),(3308295912681744384,4228835877742293504,920539965060549120,0,0),(4228835877742293504,5405517932156261376,1176682054413967872,0,0),(5405517932156261376,6909614125403888640,1504096193247627264,0,0),(6909614125403888640,8832228097509308416,1922613972105419776,0,0),(8832228097509308416,11289813258837094400,2457585161327785984,0,0),(11289813258837094400,14431226414471518208,3141413155634423808,0,0),(14431226414471518208,18446744073709551616,4015517659238033408,0,1)],xf := false,UG := [(0,1,0,0,225),(447,1000,4157257380965673079,4157257384587553052,225),(447,500,8523045004414531737,8523045012198872976,225),(1341,1000,13316353100952102983,13316353102607765459,225),(447,250,18777616554840113231,18777616575007324805,225),(447,200,25180775248158290354,25180775249187190700,225),(1341,500,32847015027344387478,32847015032827467829,225),(3129,1000,42160878559430745915,42160878583034195137,225),(447,125,53589554194952367177,53589554281796904952,225),(4023,1000,67706310388793774126,67706310390758770725,225),(447,100,85219251139801649106,85219251145549773062,225),(4917,1000,107006834876820328264,107006834892370528119,225),(1341,250,134161938394114911474,134161938433535914758,225),(5811,1000,168046676134278499354,168046676228879650322,225),(3129,500,210360724573361478000,210360724789976616987,225),(1341,200,263226578897091557093,263226579373367999999,225),(29095,4069,329033181089713619648,329033182097811447672,225),(11379,1498,411291524187974418705,411291526257679409304,225),(31171,3876,514114412816674354449,514114412845370459170,225),(21772,2565,642642999203406348825,642642999259007224109,225),(15626,1749,803303794374482253097,803303794479871412790,225),(18320,1953,1004129738851298077619,1004129739047125490347,225),(737,75,1255162142991814784959,1255162143349172303403,225),(24881,2422,1568952718446734406949,1568952719088198674939,225),(31869,3044,1730968500207321523036,1730968501033269041546,225),(39929,3777,1821697268715497412292,1821697269656380692307,225),(39605,3729,1867061778123811002746,1867061779125338909541,225),(23336,2179,1951723787420903381362,1951723788541330574601,235),(36301,3371,2010275343434489082596,2010275344641538195900,244),(32099,2972,2042553138709471006071,2042553139965818637325,250),(11476,1061,2058692168472158627081,2058692169753569543427,252),(2522,233,2066761055832088524218,2066761057126133759024,253),(5349,494,2070796251776419880420,2070796253076809403597,254),(31385,2898,2072813705100228586748,2072813706403796520167,254),(39191,3618,2075245675930187540504,2075245677237592679459,255)],BC := [(0,2,0,3608736013989309572,7215397915996426829,0,62325738980651236),(2,6,0,2328491792271189108,3815301794186201702,457146745811231247000,400575873016510959),(6,10,0,1388157240579732244,1749343569210067334,1217058024224044746225,762434749124926345),(10,14,0,651890646610590549,720302648486943697,1677401658539348798700,985966882817880466),(14,16,1,429222607847353453,445925258740109096,1904983571122602400800,1050365322252176989),(16,18,1,255264704740941433,260908022100920592,1966033860105177729900,1095089768063571855),(18,20,1,136707087048001066,138250645007760304,2006073778242079750275,1125316725336369400),(20,21,2,96832460016771023,97181444143857528,2032142824669991775075,1135445832138308777),(21,22,2,60656813405452262,60766141520944465,2041495340942185967362,1144569743293346804),(22,23,2,30958314963859840,31047208943980794,2049008915745539299350,1152056266284647258),(23,24,2,19686580605227422,19748988891613365,2055039980680961849812,1154912803728258706),(24,25,2,14184163975225183,14260431928552677,2057302592101598312925,1156302675999003208),(25,26,2,11622103981271459,11706838301808649,2058394759830680085900,1156949828348513075),(26,27,2,7115934705502923,7243829657221694,2058901238791795200412,1158081661144082986),(27,28,2,10292212307011417,7998425565473423,2151329735426871170805,1156924825504198138),(28,29,2,13648618765877989,9501191717894358,2234336057300681173456,1155788153845800835),(29,30,2,15883480766820160,10651666033204025,2289610723352866300000,1155044894055165220),(30,31,2,16468454450345409,10898322600828958,2308091009252762792268,1154839709458484997),(31,32,2,16754243491554661,11019179162604004,2317331162096172979075,1154739206416092587),(32,33,2,17123703772974675,11227308559600765,2326531035540856976065,1154617884120524182),(33,34,2,17017230334820039,11120218066568020,2326551206153787382374,1154644608497424837)],SA := [(0,121332188075407196),(1,117519765044313254),(5,56152097306331837),(9,11971073112923805),(12,2648576512300872),(13,1535072718852472),(14,876592939301121),(15,494957162124617),(17,155295082233018),(18,86743463993120),(19,48662619287142),(20,27591380357118),(21,15950380046288),(22,9515704108890),(23,5949196883873)],np := 2,RW := [(true,73,1024,[(0,1,73,1024,0,0)]),(true,109,1024,[(0,1,109,1024,1,0)]),(true,203,1024,[(0,1,1,8,5,0),(1,8,203,1024,5,1)]),(true,393,1024,[(0,1,1,8,9,0),(1,8,393,1024,9,1)]),(true,547,1024,[(0,1,1,4,13,0),(1,4,547,1024,12,1)]),(true,379,512,[(0,1,1,4,15,0),(1,4,379,512,14,1)]),(true,519,512,[(0,1,1,4,17,0),(1,4,519,512,15,1)]),(true,75,64,[(0,1,1,2,18,0),(1,2,75,64,17,1)]),(true,173,128,[(0,1,1,2,19,0),(1,2,173,128,17,1)]),(true,99,64,[(0,1,1,2,20,0),(1,2,99,64,18,1)]),(true,833,512,[(0,1,1,2,21,0),(1,2,833,512,19,1)]),(true,855,512,[(0,1,1,2,22,0),(1,2,855,512,19,2)]),(true,1731,1024,[(0,1,1,2,22,0),(1,2,1731,1024,19,2)]),(true,1775,1024,[(0,1,1,2,22,0),(1,2,1775,1024,19,2)]),(true,857,512,[(0,1,1,2,22,0),(1,2,857,512,20,2)]),(true,827,512,[(0,1,1,2,22,0),(1,2,827,512,20,2)]),(true,807,512,[(0,1,1,2,23,0),(1,2,807,512,20,2)]),(true,801,512,[(0,1,1,2,23,0),(1,2,801,512,20,2)]),(true,1597,1024,[(0,1,1,2,23,0),(1,2,1597,1024,20,2)]),(true,795,512,[(0,1,1,2,23,0),(1,2,795,512,20,2)]),(true,1591,1024,[(0,1,1,2,23,0),(1,2,1591,1024,20,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem nb : G.BC.length = 21 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 225 := rfl
theorem m2q : G.m2 = 254 := rfl
end M225_254
namespace M255_290
set_option maxRecDepth 100000 in
def G : GD := { m1 := 255,m2 := 290,gc := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,528348195059444032,210300883443762108,0,0),(528348195059444032,877705313100996608,349357118041552576,0,0),(877705313100996608,1458066146244798464,580360833143801856,0,0),(1458066146244798464,2422176162195027968,964110015950229504,0,0),(2422176162195027968,4023779974465451520,1601603812270423552,0,0),(4023779974465451520,6684404518388430848,2660624543922979328,0,0),(6684404518388430848,11104300943141765120,4419896424753334272,0,0),(11104300943141765120,18446744073709551616,7342443130567786496,0,1)],gm := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,409926484916081152,91879173300399228,0,0),(409926484916081152,528348195059444032,118421710143362880,0,0),(528348195059444032,680980189117859456,152631994058415424,0,0),(680980189117859456,877705313100996608,196725123983137152,0,0),(877705313100996608,1131261421339804032,253556108238807424,0,0),(1131261421339804032,1458066146244798208,326804724904994176,0,0),(1458066146244798208,1879279931872236544,421213785627438336,0,0),(1879279931872236544,2422176162195027456,542896230322790912,0,0),(2422176162195027456,3121907099205216768,699730937010189312,0,0),(3121907099205216768,4023779974465450496,901872875260233728,0,0),(4023779974465450496,5186190609909910528,1162410635444460032,0,0),(5186190609909910528,6684404518388427776,1498213908478517248,0,0),(6684404518388427776,8615430308341056512,1931025789952628736,0,0),(8615430308341056512,11104300943141761024,2488870634800704512,0,0),(11104300943141761024,14312169563542331392,3207868620400570368,0,0),(14312169563542331392,18446744073709551616,4134574510167220224,0,1)],gf := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,352028178743665216,33980867127983292,0,0),(352028178743665216,389639635688313728,37611456944648512,0,0),(389639635688313728,431269582569045568,41629946880731840,0,0),(431269582569045568,477347363598454400,46077781029408832,0,0),(477347363598454400,528348195059443904,51000831460989504,0,0),(528348195059443904,584798066377078144,56449871317634240,0,0),(584798066377078144,647279164831617664,62481098454539520,0,0),(647279164831617664,716435879859705600,69156715028087936,0,0),(716435879859705600,792981448868162688,76545569008457088,0,0),(792981448868162688,877705313100996224,84723864232833536,0,0),(877705313100996224,971481259423251712,93775946322255488,0,0),(971481259423251712,1075276431990777600,103795172567525888,0,0),(1075276431990777600,1190161306746401792,114884874755624192,0,0),(1190161306746401792,1317320731612995584,127159424866593792,0,0),(1317320731612995584,1458066146244796928,140745414631801344,0,0),(1458066146244796928,1613849107363566848,155782961118769920,0,0),(1613849107363566848,1786276259171102464,172427151807535616,0,0),(1786276259171102464,1977125903233213696,190849644062111232,0,0),(1977125903233213696,2188366338726173440,211240435492959744,0,0),(2188366338726173440,2422176162195025408,233809823468851968,0,0),(2422176162195025408,2680966736182254592,258790573987229184,0,0),(2680966736182254592,2967407058453666816,286440322271412224,0,0),(2967407058453666816,3284451288306487296,317044229852820480,0,0),(3284451288306487296,3635369213848144384,350917925541657088,0,0),(3635369213848144384,4023779974465445888,388410760617301504,0,0),(4023779974465445888,4453689386275762176,429909411810316288,0,0),(4453689386275762176,4929531255510678528,475841869234916352,0,0),(4929531255510678528,5456213105911484416,526681850400805888,0,0),(5456213105911484416,6039166791739142144,582953685827657728,0,0),(6039166791739142144,6684404518388419584,645237726649277440,0,0),(6684404518388419584,7398580848366390272,714176329977970688,0,0),(7398580848366390272,8189061332124655616,790480483758265344,0,0),(8189061332124655616,9063998471559079936,874937139434424320,0,0),(9063998471559079936,10032415799615205376,968417328056125440,0,0),(10032415799615205376,11104300943141742592,1071885143526537216,0,0),(11104300943141742592,12290708628781912064,1186407685640169472,0,0),(12290708628781912064,13603874694238453760,1313166065456541696,0,0),(13603874694238453760,15057342280750379008,1453467586511925248,0,0),(15057342280750379008,16666101508248639488,1608759227498260480,0,0),(16666101508248639488,18446744073709551616,1780642565460912128,0,1)],gd := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,409926484916081152,91879173300399228,0,0),(409926484916081152,528348195059444032,118421710143362880,0,0),(528348195059444032,680980189117859456,152631994058415424,0,0),(680980189117859456,877705313100996608,196725123983137152,0,0),(877705313100996608,1131261421339804032,253556108238807424,0,0),(1131261421339804032,1458066146244798208,326804724904994176,0,0),(1458066146244798208,1879279931872236544,421213785627438336,0,0),(1879279931872236544,2422176162195027456,542896230322790912,0,0),(2422176162195027456,3121907099205216768,699730937010189312,0,0),(3121907099205216768,4023779974465450496,901872875260233728,0,0),(4023779974465450496,5186190609909910528,1162410635444460032,0,0),(5186190609909910528,6684404518388427776,1498213908478517248,0,0),(6684404518388427776,8615430308341056512,1931025789952628736,0,0),(8615430308341056512,11104300943141761024,2488870634800704512,0,0),(11104300943141761024,14312169563542331392,3207868620400570368,0,0),(14312169563542331392,18446744073709551616,4134574510167220224,0,1)],xf := false,UG := [(0,1,0,0,255),(447,1000,4157257380965673079,4157257384587553052,255),(447,500,8523045004414531737,8523045012198872976,255),(1341,1000,13316353100952102983,13316353102607765459,255),(447,250,18777616554840113231,18777616575007324805,255),(447,200,25180775248158290354,25180775249187190700,255),(1341,500,32847015027344387478,32847015032827467829,255),(3129,1000,42160878559430745915,42160878583034195137,255),(447,125,53589554194952367177,53589554281796904952,255),(4023,1000,67706310388793774126,67706310390758770725,255),(447,100,85219251139801649106,85219251145549773062,255),(4917,1000,107006834876820328264,107006834892370528119,255),(1341,250,134161938394114911474,134161938433535914758,255),(5811,1000,168046676134278499354,168046676228879650322,255),(3129,500,210360724573361478000,210360724789976616987,255),(1341,200,263226578897091557093,263226579373367999999,255),(29095,4069,329033181089713619648,329033182097811447672,255),(11379,1498,411291524187974418705,411291526257679409304,255),(31171,3876,514114412816674354449,514114412845370459170,255),(21772,2565,642642999203406348825,642642999259007224109,255),(15626,1749,803303794374482253097,803303794479871412790,255),(18320,1953,1004129738851298077619,1004129739047125490347,255),(737,75,1255162142991814784959,1255162143349172303403,255),(24881,2422,1568952718446734406949,1568952719088198674939,255),(41356,3911,1824121855233927177455,1824121856177997919316,255),(27038,2521,1967016598974384174011,1967016600117087833566,255),(31137,2884,2038463979765360039678,2038463981015401214342,255),(3541,327,2071636116319878358484,2071636117621590526677,255),(35100,3221,2143811574658119896272,2143811576076304533686,266),(14057,1283,2208125852165956778543,2208125853692628208333,277),(14281,1299,2249907998018273213357,2249907999617811236106,284),(20549,1866,2270799201055553118790,2270799202692232660532,287),(1025,93,2281245952432598605943,2281245954088028367676,289),(31711,2876,2286467599001189660956,2286467600666035824738,290),(19443,1763,2289079019862618429214,2289079021532184972116,290),(31273,2835,2292148330114188486537,2292148331789312549466,291)],BC := [(0,2,0,3607347302513211573,7212868039661605357,0,62234815870812824),(2,6,0,2328849630429688899,3816257812207909134,517973288046380272725,399941570898519594),(6,10,0,1390814699917371449,1753094996426778046,1378996027701947044912,761073235150259184),(10,14,0,656917783144904550,726277479973820807,1900591572420052667317,983941697396579487),(14,18,1,257437071232515440,268283683216363637,2158454835454868800095,1092623995038156193),(18,20,1,144264190857572968,146393995118402930,2272995795115526730382,1122627033498340650),(20,21,2,104531657523911813,105396743928823604,2302533508810802893095,1132725682354556307),(21,22,2,68703667360736970,69304134120822736,2313130442179362998580,1141757466824383682),(22,23,2,39317774084078894,39877363320207500,2321643750174083816205,1149161253875408127),(23,24,2,22549886833494398,23128471095013280,2328477290090196458542,1153393116086816944),(24,25,2,14967447758981845,15566447827508336,2332309835644230959340,1155308383795482043),(25,26,2,11551040989119563,12164885880642302,2334023789968311983820,1156170893680195018),(26,27,2,10040221948179499,10661584293100103,2334791068745808892792,1156552273644111945),(27,28,2,6887398374195531,7543894653848590,2335129397290613504077,1157343608648834023),(28,29,2,9600258274615726,8087767997726780,2436590784040443906778,1156351614704007240),(29,30,2,12740030865585988,9383299852595875,2537988026466487861706,1155281822231071286),(30,31,2,14715468978168162,10333691923741434,2602528617376101399836,1154620329454552481),(31,32,2,15455240276018007,10665557082602590,2630218498125625587610,1154366631321777378),(32,33,2,15994905737578919,10943694181930509,2648646073091321576679,1154186710508596415),(33,34,2,16259737899596060,11080660646510247,2657860018329131075500,1154098278578586412),(34,35,2,16149749565200804,10970082454697797,2657884480260343992905,1154125875680131704)],SA := [(0,121686463176512601),(1,117861806322425401),(5,56296643807515896),(9,11989568494299071),(12,2647413541750807),(13,1532715720203152),(15,492585748512242),(17,153708035013858),(18,85507750486396),(19,47706382763815),(20,26843095274389),(21,15349308302559),(22,9015428570142),(23,5516983417058)],np := 2,RW := [(true,33,512,[(0,1,33,512,0,0)]),(true,99,1024,[(0,1,99,1024,1,0)]),(true,23,128,[(0,1,1,8,5,0),(1,8,23,128,5,1)]),(true,179,512,[(0,1,1,8,9,0),(1,8,179,512,9,1)]),(true,87,128,[(0,1,1,4,13,0),(1,4,87,128,12,1)]),(true,955,1024,[(0,1,1,4,17,0),(1,4,955,1024,15,1)]),(true,277,256,[(0,1,1,2,18,0),(1,2,277,256,17,1)]),(true,321,256,[(0,1,1,2,19,0),(1,2,321,256,18,1)]),(true,369,256,[(0,1,1,2,20,0),(1,2,369,256,18,1)]),(true,805,512,[(0,1,1,2,21,0),(1,2,805,512,19,1)]),(true,1675,1024,[(0,1,1,2,22,0),(1,2,1675,1024,20,2)]),(true,1705,1024,[(0,1,1,2,22,0),(1,2,1705,1024,20,2)]),(true,859,512,[(0,1,1,2,23,0),(1,2,859,512,20,2)]),(true,1753,1024,[(0,1,1,2,23,0),(1,2,1753,1024,20,2)]),(true,53,32,[(0,1,1,2,23,0),(1,2,53,32,20,2)]),(true,1635,1024,[(0,1,1,2,23,0),(1,2,1635,1024,20,2)]),(true,399,256,[(0,1,1,2,23,0),(1,2,399,256,21,2)]),(true,395,256,[(0,1,1,2,23,0),(1,2,395,256,21,2)]),(true,1569,1024,[(0,1,1,2,23,0),(1,2,1569,1024,21,2)]),(true,391,256,[(0,1,1,2,23,0),(1,2,391,256,21,2)]),(true,1565,1024,[(0,1,1,2,23,0),(1,2,1565,1024,21,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem nb : G.BC.length = 21 := by decide +kernel
theorem npq : G.np = 2 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20), by rw [npq]; exact (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1), by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 255 := rfl
theorem m2q : G.m2 = 290 := rfl
end M255_290
theorem leaf (m : ℕ) (hm : 121 ≤ m) (hm' : m ≤ 290) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  rcases Nat.lt_or_ge m 128 with h0 | h0
  · exact group_H4L M121_127.G M121_127.ok M121_127.lf m (by rw [M121_127.m1q]; omega) (by rw [M121_127.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 136 with h1 | h1
  · exact group_H4L M128_135.G M128_135.ok M128_135.lf m (by rw [M128_135.m1q]; omega) (by rw [M128_135.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 145 with h2 | h2
  · exact group_H4L M136_144.G M136_144.ok M136_144.lf m (by rw [M136_144.m1q]; omega) (by rw [M136_144.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 156 with h3 | h3
  · exact group_H4L M145_155.G M145_155.ok M145_155.lf m (by rw [M145_155.m1q]; omega) (by rw [M145_155.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 168 with h4 | h4
  · exact group_H4L M156_167.G M156_167.ok M156_167.lf m (by rw [M156_167.m1q]; omega) (by rw [M156_167.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 182 with h5 | h5
  · exact group_H4L M168_181.G M168_181.ok M168_181.lf m (by rw [M168_181.m1q]; omega) (by rw [M168_181.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 201 with h6 | h6
  · exact group_H4L M182_200.G M182_200.ok M182_200.lf m (by rw [M182_200.m1q]; omega) (by rw [M182_200.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 225 with h7 | h7
  · exact group_H4L M201_224.G M201_224.ok M201_224.lf m (by rw [M201_224.m1q]; omega) (by rw [M201_224.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 255 with h8 | h8
  · exact group_H4L M225_254.G M225_254.ok M225_254.lf m (by rw [M225_254.m1q]; omega) (by rw [M225_254.m2q]; omega) a b ha hab hτ hout
  exact group_H4L M255_290.G M255_290.ok M255_290.lf m (by rw [M255_290.m1q]; omega) (by rw [M255_290.m2q]; omega) a b ha hab hτ hout
end WDHPC5

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H4_R1_H2_R1.H3 := fun m hm hm' a b ha hab hτ hout =>
  WDHPC5.H4_of_C m a b (WDHPC5.leaf m hm hm' a b ha hab hτ hout)
