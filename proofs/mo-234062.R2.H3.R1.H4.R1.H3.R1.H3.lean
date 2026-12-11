import OMAReductions.R_mo_234062_R2_H3_R1_H4_R1_H3_R1

/-! # mo-234062 path cells: 13248 <= m <= 26353 (8 m-groups)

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
namespace M13248_14894
set_option maxRecDepth 100000 in
def G : GD := { m1 := 13248,m2 := 14894,gc := [(0,1238535254042537,0,0,0),(1238535254042537,2477070508085074,0,1,0),(2477070508085074,3715605762127612,0,1,0),(3715605762127612,4954141016170149,0,1,0),(4954141016170149,6192676270212686,6192676270212686,0,3),(6192676270212686,16831915625832150,10639239355619464,0,0),(16831915625832150,45749748779521168,28917833153689018,0,0),(45749748779521168,124349453735205568,78599704955684400,0,0),(124349453735205568,337986263460436608,213636809725231040,0,0),(337986263460436608,918658754474333056,580672491013896448,0,0),(918658754474333056,2496947356770671616,1578288602296338560,0,0),(2496947356770671616,6786792236091665408,4289844879320993792,0,0),(6786792236091665408,18446744073709551616,11659951837617886208,0,1)],gm := [(0,1238535254042537,0,0,0),(1238535254042537,2477070508085074,0,1,0),(2477070508085074,3715605762127612,0,1,0),(3715605762127612,4954141016170149,0,1,0),(4954141016170149,6192676270212686,6192676270212686,0,3),(6192676270212686,10209534978553766,4016858708341080,0,0),(10209534978553766,16831915625832150,6622380647278384,0,0),(16831915625832150,27749881285510348,10917965659678198,0,0),(27749881285510348,45749748779521160,17999867494010812,0,0),(45749748779521160,75425169998193200,29675421218672040,0,0),(75425169998193200,124349453735205520,48924283737012320,0,0),(124349453735205520,205008310151829056,80658856416623536,0,0),(205008310151829056,337986263460436480,132977953308607424,0,0),(337986263460436480,557219920516126400,219233657055689920,0,0),(557219920516126400,918658754474332672,361438833958206272,0,0),(918658754474332672,1514543676741915904,595884922267583232,0,0),(1514543676741915904,2496947356770670592,982403680028754688,0,0),(2496947356770670592,4116583891391111168,1619636534620440576,0,0),(4116583891391111168,6786792236091662336,2670208344700551168,0,0),(6786792236091662336,11189022274560980992,4402230038469318656,0,0),(11189022274560980992,18446744073709551616,7257721799148570624,0,1)],gf := [(0,1238535254042537,0,0,0),(1238535254042537,2477070508085074,0,1,0),(2477070508085074,3715605762127612,0,1,0),(3715605762127612,4954141016170149,0,1,0),(4954141016170149,6192676270212686,6192676270212686,0,3),(6192676270212686,7563614938959082,1370938668746396,0,0),(7563614938959082,9238052894839956,1674437955880874,0,0),(9238052894839956,11283179005884948,2045126111044992,0,0),(11283179005884948,13781056455084134,2497877449199186,0,0),(13781056455084134,16831915625832148,3050859170748014,0,0),(16831915625832148,20558175968476776,3726260342644628,0,0),(20558175968476776,25109358230279356,4551182261802580,0,0),(25109358230279356,30668084158013544,5558725927734188,0,0),(30668084158013544,37457404418597024,6789320260583480,0,0),(37457404418597024,45749748779521152,8292344360924128,0,0),(45749748779521152,55877857685999592,10128108906478440,0,0),(55877857685999592,68248133877720144,12370276191720552,0,0),(68248133877720144,83356949795128672,15108815917408528,0,0),(83356949795128672,101810565129839056,18453615334710384,0,0),(101810565129839056,124349453735205472,22538888605366416,0,0),(124349453735205472,151878016044055072,27528562308849600,0,0),(151878016044055072,185500869240631040,33622853196575968,0,0),(185500869240631040,226567171374218208,41066302133587168,0,0),(226567171374218208,276724757973644864,50157586599426656,0,0),(276724757973644864,337986263460436288,61261505486791424,0,0),(337986263460436288,412809880563079616,74823617102643328,0,0),(412809880563079616,504197998302531520,91388117739451904,0,0),(504197998302531520,615817676518607616,111619678216076096,0,0),(615817676518607616,752147791124763776,136330114606156160,0,0),(752147791124763776,918658754474332160,166510963349568384,0,0),(918658754474332160,1122032022337405440,203373267863073280,0,0),(1122032022337405440,1370428195473909504,248396173136504064,0,0),(1370428195473909504,1673814473705922048,303386278232012544,0,0),(1673814473705922048,2044364601983826688,370550128277904640,0,0),(2044364601983826688,2496947356770668544,452582754786841856,0,0),(2496947356770668544,3049723173857494016,552775817086825472,0,0),(3049723173857494016,3724872858029445120,675149684171951104,0,0),(3724872858029445120,4549487614947956224,824614756918511104,0,0),(4549487614947956224,5556656118865368064,1007168503917411840,0,0),(5556656118865368064,6786792236091657216,1230136117226289152,0,0),(6786792236091657216,8289256680738998272,1502464444647341056,0,0),(8289256680738998272,10124337673661497344,1835080992922499072,0,0),(10124337673661497344,12365670080949078016,2241332407287580672,0,0),(12365670080949078016,15103190102862194688,2737520021913116672,0,0),(15103190102862194688,18446744073709551616,3343553970847356928,0,1)],gd := [(0,1238535254042537,0,0,0),(1238535254042537,2477070508085074,0,1,0),(2477070508085074,3715605762127612,0,1,0),(3715605762127612,4954141016170149,0,1,0),(4954141016170149,6192676270212686,6192676270212686,0,3),(6192676270212686,10209534978553766,4016858708341080,0,0),(10209534978553766,16831915625832150,6622380647278384,0,0),(16831915625832150,27749881285510348,10917965659678198,0,0),(27749881285510348,45749748779521160,17999867494010812,0,0),(45749748779521160,75425169998193200,29675421218672040,0,0),(75425169998193200,124349453735205520,48924283737012320,0,0),(124349453735205520,205008310151829056,80658856416623536,0,0),(205008310151829056,337986263460436480,132977953308607424,0,0),(337986263460436480,557219920516126400,219233657055689920,0,0),(557219920516126400,918658754474332672,361438833958206272,0,0),(918658754474332672,1514543676741915904,595884922267583232,0,0),(1514543676741915904,2496947356770670592,982403680028754688,0,0),(2496947356770670592,4116583891391111168,1619636534620440576,0,0),(4116583891391111168,6786792236091662336,2670208344700551168,0,0),(6786792236091662336,11189022274560980992,4402230038469318656,0,0),(11189022274560980992,18446744073709551616,7257721799148570624,0,1)],xf := false,UG := [(0,1,0,0,13248),(447,1000,4157257380965673079,4157257384587553052,13248),(447,500,8523045004414531737,8523045012198872976,13248),(1341,1000,13316353100952102983,13316353102607765459,13248),(447,250,18777616554840113231,18777616575007324805,13248),(447,200,25180775248158290354,25180775249187190700,13248),(1341,500,32847015027344387478,32847015032827467829,13248),(3129,1000,42160878559430745915,42160878583034195137,13248),(447,125,53589554194952367177,53589554281796904952,13248),(4023,1000,67706310388793774126,67706310390758770725,13248),(447,100,85219251139801649106,85219251145549773062,13248),(4917,1000,107006834876820328264,107006834892370528119,13248),(1341,250,134161938394114911474,134161938433535914758,13248),(5811,1000,168046676134278499354,168046676228879650322,13248),(3129,500,210360724573361478000,210360724789976616987,13248),(1341,200,263226578897091557093,263226579373367999999,13248),(29095,4069,329033181089713619648,329033182097811447672,13248),(11379,1498,411291524187974418705,411291526257679409304,13248),(31171,3876,514114412816674354449,514114412845370459170,13248),(21772,2565,642642999203406348825,642642999259007224109,13248),(15626,1749,803303794374482253097,803303794479871412790,13248),(18320,1953,1004129738851298077619,1004129739047125490347,13248),(737,75,1255162142991814784959,1255162143349172303403,13248),(24881,2422,1568952718446734406949,1568952719088198674939,13248),(43209,4031,1961190127625513725484,1961190128759701238489,13248),(29019,2599,2451488502304954837014,2451488504282710394332,13248),(24164,2081,3064360584458483179720,3064360587863384001751,13248),(25153,2086,3830450808091732493717,3830450813884663135887,13248),(42277,3381,4788063489102512472021,4788063498850760476585,13248),(18079,1396,5985079250547148668857,5985079266784781982186,13248),(12794,955,7481349736802858146316,7481349763593723763166,13248),(37155,2684,9351686765529434113412,9351686809341006320569,13248),(8788,615,11689608057418727393201,11689608128470339134729,13248),(31726,2153,14612010470577889259521,14612010584908975479551,13248),(59225,3901,18265014869290051886751,18265015051915973342347,13248),(55793,3570,22831266111679868443064,22831266401382723582178,13248),(54316,3379,28539082302558781117581,28539082305727355520543,13248),(66497,4043,34387920702808209396175,34387920707407715852934,13248),(8032,483,37663262708482102816993,37663262713990690207844,13248),(49709,2974,39300935114347571085195,39300935120339153041239,13248),(36739,2193,40061283052438928781526,40061283058661143445009,13248),(19262,1145,41485297392256527251982,41485297398921503792889,13799),(9555,566,42725592499208751468241,42725592506270799539241,14352),(1133,67,43345775943051472791930,43345775950316038278500,14631),(12812,757,43655826901373513984584,43655826908740314332795,14770),(45428,2683,43810861352332581582733,43810861359750748953847,14840),(66776,3943,43888380032395645506942,43888380039839558708939,14875),(57349,3386,43927139300700127516945,43927139308156928760316,14893),(15059,889,43974687083124666608530,43974687090597292490152,14914)],BC := [(0,2,0,3597983551505037311,7195927840232249449,0,61544594185611439),(2,6,0,2332767850075646357,3824643562794462043,26864820500648793655104,395077756014022354),(6,10,0,1412702883798113098,1782223012211866587,71521990825139440957728,750506603533729976),(10,14,0,697692589938806741,772329326435810581,98574680618546948477856,968031301359048491),(14,18,0,309984913156579874,323552366243405645,111948826419134302658112,1073572545542788918),(18,22,0,130388096343465389,132750761750118066,117889523347467214126656,1120104417153347577),(22,26,0,52760113453451541,53202412222075895,120412662301796344917408,1139802034599098240),(26,30,1,20611490702812224,20726349743106176,121461961050268050475008,1147883557856561597),(30,32,1,12344947193516131,12426274827883432,121894409514961248069312,1149958893301147249),(32,33,2,9653649144443606,9719703772908589,122002657010371216469376,1150628533551437094),(33,34,2,7268804153225108,7338465922118627,122041168223577828691392,1151225009486691248),(34,35,2,5347751607127271,5422177874690691,122071985965622088857088,1151705461301464566),(35,36,2,3798194273035763,3878107814857951,122096645745291650529216,1152092987353928614),(36,37,2,2734477140251625,2819261285890822,122116377168387397824768,1152359016715367678),(37,38,2,2279996543238888,2367154031557228,122129802998034161765472,1152472697561073115),(38,39,2,2080427084853427,2168719307077271,122135500496942783375328,1152522613739461781),(39,40,2,1993163048692032,2081969717491338,122137993209656024129664,1152544439804126085),(40,41,2,1838042094615852,1927843368606173,122139081280127048311872,1152583224442230184),(41,42,2,1875927885205730,1889259668598642,127221001038160462933354,1152567609443559272),(42,43,2,1962857612146657,1910173247260875,132321137447936785743408,1152540281428494188),(43,44,2,2001720861546371,1919389353218046,134894267099023399261287,1152527935819112875),(44,45,2,2019831044738000,1923556545966094,136176224934731023322770,1152522142763216224),(45,46,2,2028715473282784,1925617484502729,136821814474440856290600,1152519295159992128),(46,47,2,2033086985885041,1926625813480866,137144609426793904608750,1152517891698513128),(47,48,2,2032755378464254,1924576579783066,137310616852290236743666,1152517815529286795)],SA := [(0,137485390648183565),(1,133158340155450150),(5,63418060243451808),(9,13389135916015221),(13,1671619506749306),(17,156462546675536),(21,12621912747115),(25,948478283172),(29,70301630788),(31,19551703074),(32,10483881138),(33,5740533449),(34,3250240363),(35,1936549191),(36,1239375571),(37,913282073),(38,805992111)],np := 3,RW := [(true,3,1024,[(0,1,3,1024,0,0)]),(true,1,256,[(0,1,1,256,1,0)]),(true,7,1024,[(0,1,7,1024,5,0)]),(true,7,512,[(0,1,7,512,9,0)]),(true,29,1024,[(0,1,1,64,13,0),(1,64,29,1024,13,1)]),(true,31,512,[(0,1,1,32,17,0),(1,32,31,512,17,1)]),(true,1,8,[(0,1,1,32,21,0),(1,32,1,8,21,1)]),(true,33,128,[(0,1,1,16,25,0),(1,16,33,128,25,1)]),(true,47,128,[(0,1,1,8,29,0),(1,8,47,128,29,1)]),(true,447,1024,[(0,1,1,4,31,0),(1,4,447,1024,31,1)]),(true,531,1024,[(0,1,1,4,32,0),(1,4,531,1024,31,1)]),(true,629,1024,[(0,1,1,4,33,0),(1,4,629,1024,32,1)]),(true,743,1024,[(0,1,1,4,34,0),(1,4,743,1024,33,1)]),(true,851,1024,[(0,1,1,4,35,0),(1,4,851,1024,34,2)]),(true,453,512,[(0,1,1,4,36,0),(1,4,453,512,34,2)]),(true,933,1024,[(0,1,1,4,36,0),(1,4,933,1024,35,2)]),(true,945,1024,[(0,1,1,4,37,0),(1,4,945,1024,35,2)]),(true,121,128,[(0,1,1,4,37,0),(1,4,121,128,35,2)]),(true,473,512,[(0,1,1,4,37,0),(1,4,473,512,35,2)]),(true,917,1024,[(0,1,1,4,38,0),(1,4,917,1024,35,2)]),(true,903,1024,[(0,1,1,4,38,0),(1,4,903,1024,35,2)]),(true,7,8,[(0,1,1,4,38,0),(1,4,7,8,35,2)]),(true,223,256,[(0,1,1,4,38,0),(1,4,223,256,35,2)]),(true,891,1024,[(0,1,1,4,38,0),(1,4,891,1024,35,2)]),(true,445,512,[(0,1,1,4,38,0),(1,4,445,512,35,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem blk24 : blkOK G 24 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem row24 : rowOK' G 24 = true := by decide +kernel
theorem nb : G.BC.length = 25 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23) blk24), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23) row24)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 13248 := rfl
theorem m2q : G.m2 = 14894 := rfl
end M13248_14894
namespace M14895_16614
set_option maxRecDepth 100000 in
def G : GD := { m1 := 14895,m2 := 16614,gc := [(0,1110313234242780,0,0,0),(1110313234242780,2220626468485560,0,1,0),(2220626468485560,3330939702728340,0,1,0),(3330939702728340,4441252936971121,0,1,0),(4441252936971121,5551566171213901,5551566171213901,0,3),(5551566171213901,15296904167889916,9745337996676015,0,0),(15296904167889916,42149416922187688,26852512754297772,0,0),(42149416922187688,116139404900610368,73989987978422680,0,0),(116139404900610368,320013000311934912,203873595411324544,0,0),(320013000311934912,881770665660679936,561757665348745024,0,0),(881770665660679936,2429649751921909760,1547879086261229824,0,0),(2429649751921909760,6694708893033016320,4265059141111106560,0,0),(6694708893033016320,18446744073709551616,11752035180676535296,0,1)],gm := [(0,1110313234242780,0,0,0),(1110313234242780,2220626468485560,0,1,0),(2220626468485560,3330939702728340,0,1,0),(3330939702728340,4441252936971121,0,1,0),(4441252936971121,5551566171213901,5551566171213901,0,3),(5551566171213901,9215301172656192,3663735001442291,0,0),(9215301172656192,15296904167889916,6081602995233724,0,0),(15296904167889916,25392037952695772,10095133784805856,0,0),(25392037952695772,42149416922187688,16757378969491916,0,0),(42149416922187688,69965764472709048,27816347550521360,0,0),(69965764472709048,116139404900610400,46173640427901352,0,0),(116139404900610400,192785163891537504,76645758990927104,0,0),(192785163891537504,320013000311934976,127227836420397472,0,0),(320013000311934976,531204363974098368,211191363662163392,0,0),(531204363974098368,881770665660680192,350566301686581824,0,0),(881770665660680192,1463691866163944448,581921200503264256,0,0),(1463691866163944448,2429649751921910784,965957885757966336,0,0),(2429649751921910784,4033087874215870464,1603438122293959680,0,0),(4033087874215870464,6694708893033020416,2661621018817149952,0,0),(6694708893033020416,11112856590353694720,4418147697320674304,0,0),(11112856590353694720,18446744073709551616,7333887483355856896,0,1)],gf := [(0,1110313234242780,0,0,0),(1110313234242780,2220626468485560,0,1,0),(2220626468485560,3330939702728340,0,1,0),(3330939702728340,4441252936971121,0,1,0),(4441252936971121,5551566171213901,5551566171213901,0,3),(5551566171213901,6799126567389382,1247560396175481,0,0),(6799126567389382,8327041532726955,1527914965337573,0,0),(8327041532726955,10198312974541902,1871271441814947,0,0),(10198312974541902,12490100730006778,2291787755464876,0,0),(12490100730006778,15296904167889918,2806803437883140,0,0),(15296904167889918,18734458766969524,3437554599079606,0,0),(18734458766969524,22944508342284792,4210049575315268,0,0),(22944508342284792,28100649696769164,5156141354484372,0,0),(28100649696769164,34415490696101820,6314840999332656,0,0),(34415490696101820,42149416922187696,7733926226085876,0,0),(42149416922187696,51621328388661672,9471911466473976,0,0),(51621328388661672,63221789035171728,11600460646510056,0,0),(63221789035171728,77429131205497552,14207342170325824,0,0),(77429131205497552,94829179160096960,17400047954599408,0,0),(94829179160096960,116139404900610432,21310225740513472,0,0),(116139404900610432,142238512345403504,26099107444793072,0,0),(142238512345403504,174202669727362848,31964157381959344,0,0),(174202669727362848,213349884217355040,39147214489992192,0,0),(213349884217355040,261294348512553472,47944464295198432,0,0),(261294348512553472,320013000311935104,58718651799381632,0,0),(320013000311935104,391927039186331776,71914038874396672,0,0),(391927039186331776,480001762102274112,88074722915942336,0,0),(480001762102274112,587868834208577024,107867072106302912,0,0),(587868834208577024,719976036588208384,132107202379631360,0,0),(719976036588208384,881770665660680576,161794629072472192,0,0),(881770665660680576,1079924146509314304,198153480848633728,0,0),(1079924146509314304,1322607121818970880,242682975309656576,0,0),(1322607121818970880,1619826359416600576,297219237597629696,0,0),(1619826359416600576,1983837370429622016,364011011013021440,0,0),(1983837370429622016,2429649751921911808,445812381492289792,0,0),(2429649751921911808,2975646091259892224,545996339337980416,0,0),(2975646091259892224,3644339952055301632,668693860795409408,0,0),(3644339952055301632,4463304196408369664,818964244353068032,0,0),(4463304196408369664,5466307921806703616,1003003725398333952,0,0),(5466307921806703616,6694708893033024512,1228400971226320896,0,0),(6694708893033024512,8199158884492918784,1504449991459894272,0,0),(8199158884492918784,10041692250893746176,1842533366400827392,0,0),(10041692250893746176,12298283846208907264,2256591595315161088,0,0),(12298283846208907264,15061981763926429696,2763697917717522432,0,0),(15061981763926429696,18446744073709551616,3384762309783121920,0,1)],gd := [(0,1110313234242780,0,0,0),(1110313234242780,2220626468485560,0,1,0),(2220626468485560,3330939702728340,0,1,0),(3330939702728340,4441252936971121,0,1,0),(4441252936971121,5551566171213901,5551566171213901,0,3),(5551566171213901,9215301172656192,3663735001442291,0,0),(9215301172656192,15296904167889916,6081602995233724,0,0),(15296904167889916,25392037952695772,10095133784805856,0,0),(25392037952695772,42149416922187688,16757378969491916,0,0),(42149416922187688,69965764472709048,27816347550521360,0,0),(69965764472709048,116139404900610400,46173640427901352,0,0),(116139404900610400,192785163891537504,76645758990927104,0,0),(192785163891537504,320013000311934976,127227836420397472,0,0),(320013000311934976,531204363974098368,211191363662163392,0,0),(531204363974098368,881770665660680192,350566301686581824,0,0),(881770665660680192,1463691866163944448,581921200503264256,0,0),(1463691866163944448,2429649751921910784,965957885757966336,0,0),(2429649751921910784,4033087874215870464,1603438122293959680,0,0),(4033087874215870464,6694708893033020416,2661621018817149952,0,0),(6694708893033020416,11112856590353694720,4418147697320674304,0,0),(11112856590353694720,18446744073709551616,7333887483355856896,0,1)],xf := false,UG := [(0,1,0,0,14895),(447,1000,4157257380965673079,4157257384587553052,14895),(447,500,8523045004414531737,8523045012198872976,14895),(1341,1000,13316353100952102983,13316353102607765459,14895),(447,250,18777616554840113231,18777616575007324805,14895),(447,200,25180775248158290354,25180775249187190700,14895),(1341,500,32847015027344387478,32847015032827467829,14895),(3129,1000,42160878559430745915,42160878583034195137,14895),(447,125,53589554194952367177,53589554281796904952,14895),(4023,1000,67706310388793774126,67706310390758770725,14895),(447,100,85219251139801649106,85219251145549773062,14895),(4917,1000,107006834876820328264,107006834892370528119,14895),(1341,250,134161938394114911474,134161938433535914758,14895),(5811,1000,168046676134278499354,168046676228879650322,14895),(3129,500,210360724573361478000,210360724789976616987,14895),(1341,200,263226578897091557093,263226579373367999999,14895),(29095,4069,329033181089713619648,329033182097811447672,14895),(11379,1498,411291524187974418705,411291526257679409304,14895),(31171,3876,514114412816674354449,514114412845370459170,14895),(21772,2565,642642999203406348825,642642999259007224109,14895),(15626,1749,803303794374482253097,803303794479871412790,14895),(18320,1953,1004129738851298077619,1004129739047125490347,14895),(737,75,1255162142991814784959,1255162143349172303403,14895),(24881,2422,1568952718446734406949,1568952719088198674939,14895),(43209,4031,1961190127625513725484,1961190128759701238489,14895),(29019,2599,2451488502304954837014,2451488504282710394332,14895),(24164,2081,3064360584458483179720,3064360587863384001751,14895),(25153,2086,3830450808091732493717,3830450813884663135887,14895),(42277,3381,4788063489102512472021,4788063498850760476585,14895),(18079,1396,5985079250547148668857,5985079266784781982186,14895),(12794,955,7481349736802858146316,7481349763593723763166,14895),(37155,2684,9351686765529434113412,9351686809341006320569,14895),(8788,615,11689608057418727393201,11689608128470339134729,14895),(31726,2153,14612010470577889259521,14612010584908975479551,14895),(59225,3901,18265014869290051886751,18265015051915973342347,14895),(55793,3570,22831266111679868443064,22831266401382723582178,14895),(54316,3379,28539082302558781117581,28539082305727355520543,14895),(10689,647,35673856948705376412933,35673856953652693575132,14895),(56129,3353,39803409014867913971491,39803409021011456765388,14895),(8477,503,42115958319210658833528,42115958326076211198331,14895),(67848,4013,43272244174523600958032,43272244181764017254997,14895),(11151,656,45296201904903824817925,45296201912822439906387,15515),(57821,3391,46508799520934461689569,46508799529272745022706,16071),(49319,2888,47115094025557951371027,47115094034109794654023,16351),(19739,1155,47418243071725312195497,47418243080384864562917,16492),(25354,1483,47569817139027932511585,47569817147741571039476,16562),(56993,3333,47645603790951211550343,47645603799691951276748,16597),(29503,1725,47730928688769319946935,47730928697540617287606,16637)],BC := [(0,2,0,3597965022790327612,7195894793814995530,0,61543008240842680),(2,6,0,2332781148344451866,3824667270712997089,30204567534072109634325,395066292128023352),(6,10,0,1412761385088048995,1782295817423779825,80413371903863581313850,750480977996774775),(10,14,0,697800178766124955,772444389647510323,110829164029612076660917,967991735010095347),(14,18,0,310139290497334995,323705816918347612,125865940100184067865467,1073520302817256601),(18,22,0,130587088868337286,132940862362968487,132545165132301916011682,1120040448823224705),(22,26,0,53002534087325648,53428417689556924,135381972508031145712950,1139726892853451877),(26,30,1,20842752308426587,20940881491209698,136561716661202225483085,1147811745594684332),(30,32,1,12592880966922432,12654671859104695,137047925711306097784057,1149882881244439060),(32,34,1,7241771656060544,7306450634442500,137169630182974746752257,1151221826981323416),(34,35,2,5589656727518871,5644131321656806,137247577888260589488675,1151631394233587487),(35,36,2,4047165788927133,4105960102803553,137275303291465372713675,1152017145368771442),(36,37,2,2802180594844016,2865743938064015,137297487660850027871077,1152328485471239604),(37,38,2,2281589270389387,2347473171253850,137315237748451426543005,1152458700980250984),(38,39,2,2033568626444558,2100697143994298,137322604612635543059422,1152520731544751623),(39,40,2,1919241188670501,1986971029483667,137326099162811344043580,1152549324922900174),(40,41,2,1732745590153964,1801549495862103,137327706416436418441260,1152595953945411913),(41,42,2,1776011973736352,1776694665944124,143046656589864610736987,1152579685098388753),(42,43,2,1844646799903607,1792475255100213,148174490992797930113062,1152558065643539350),(43,44,2,1875593825175193,1799445910001975,150756858201691647863596,1152548220798671313),(44,45,2,1890380421663320,1802769982709666,152057264312316590085670,1152543495224688653),(45,46,2,1897467945814989,1804312288274939,152702857944272991602702,1152541220376609489),(46,47,2,1897228309663302,1801334977614219,153025654907298430992213,1152541030687408100)],SA := [(0,138001725763354080),(1,133659100918975321),(5,63655922281057179),(9,13438367099903679),(13,1677660095789624),(17,157003487151375),(21,12659831812912),(25,950043002882),(29,70095935305),(30,36728570754),(31,19368278600),(32,10323366320),(33,5600180317),(34,3125798979),(35,1823934540),(36,1135214419),(37,768421237),(38,656676491)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,3,1024,[(0,1,3,1024,1,0)]),(true,3,512,[(0,1,3,512,5,0)]),(true,13,1024,[(0,1,13,1024,9,0)]),(true,13,512,[(0,1,1,64,13,0),(1,64,13,512,13,1)]),(true,7,128,[(0,1,1,32,17,0),(1,32,7,128,17,1)]),(true,117,1024,[(0,1,1,32,21,0),(1,32,117,1024,21,1)]),(true,241,1024,[(0,1,1,16,25,0),(1,16,241,1024,25,1)]),(true,343,1024,[(0,1,1,8,29,0),(1,8,343,1024,29,1)]),(true,485,1024,[(0,1,1,4,31,0),(1,4,485,1024,30,1)]),(true,575,1024,[(0,1,1,4,33,0),(1,4,575,1024,32,1)]),(true,85,128,[(0,1,1,4,34,0),(1,4,85,128,33,1)]),(true,401,512,[(0,1,1,4,35,0),(1,4,401,512,34,1)]),(true,433,512,[(0,1,1,4,36,0),(1,4,433,512,35,2)]),(true,225,256,[(0,1,1,4,36,0),(1,4,225,256,35,2)]),(true,917,1024,[(0,1,1,4,37,0),(1,4,917,1024,35,2)]),(true,947,1024,[(0,1,1,4,37,0),(1,4,947,1024,35,2)]),(true,231,256,[(0,1,1,4,38,0),(1,4,231,256,36,2)]),(true,449,512,[(0,1,1,4,38,0),(1,4,449,512,36,2)]),(true,885,1024,[(0,1,1,4,38,0),(1,4,885,1024,36,2)]),(true,879,1024,[(0,1,1,4,38,0),(1,4,879,1024,36,2)]),(true,219,256,[(0,1,1,4,38,0),(1,4,219,256,36,2)]),(true,875,1024,[(0,1,1,4,38,0),(1,4,875,1024,36,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem nb : G.BC.length = 23 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 14895 := rfl
theorem m2q : G.m2 = 16614 := rfl
end M14895_16614
namespace M16615_18434
set_option maxRecDepth 100000 in
def G : GD := { m1 := 16615,m2 := 18434,gc := [(0,1000691335234325,0,0,0),(1000691335234325,2001382670468650,0,1,0),(2001382670468650,3002074005702975,0,1,0),(3002074005702975,4002765340937300,0,1,0),(4002765340937300,5003456676171626,5003456676171626,0,3),(5003456676171626,13966942365260028,8963485689088402,0,0),(13966942365260028,38988141930661544,25021199565401516,0,0),(38988141930661544,108833785624138576,69845643693477032,0,0),(108833785624138576,303805011132521280,194971225508382704,0,0),(303805011132521280,848059123000500096,544254111867978816,0,0),(848059123000500096,2367321965570399232,1519262842569899136,0,0),(2367321965570399232,6608281352889583616,4240959387319184384,0,0),(6608281352889583616,18446744073709551616,11838462720819968000,0,1)],gm := [(0,1000691335234325,0,0,0),(1000691335234325,2001382670468650,0,1,0),(2001382670468650,3002074005702975,0,1,0),(3002074005702975,4002765340937300,0,1,0),(4002765340937300,5003456676171626,5003456676171626,0,3),(5003456676171626,8359604716920808,3356148040749182,0,0),(8359604716920808,13966942365260028,5607337648339220,0,0),(13966942365260028,23335490808511568,9368548443251540,0,0),(23335490808511568,38988141930661552,15652651122149984,0,0),(38988141930661552,65140057420646384,26151915489984832,0,0),(65140057420646384,108833785624138576,43693728203492192,0,0),(108833785624138576,181835776053932416,73001990429793840,0,0),(181835776053932416,303805011132521344,121969235078588928,0,0),(303805011132521344,507587048006746624,203782036874225280,0,0),(507587048006746624,848059123000500352,340472074993753728,0,0),(848059123000500352,1416908250375250688,568849127374750336,0,0),(1416908250375250688,2367321965570400256,950413715195149568,0,0),(2367321965570400256,3955240776661365248,1587918811090964992,0,0),(3955240776661365248,6608281352889586688,2653040576228221440,0,0),(6608281352889586688,11040891036679118848,4432609683789532160,0,0),(11040891036679118848,18446744073709551616,7405853037030432768,0,1)],gf := [(0,1000691335234325,0,0,0),(1000691335234325,2001382670468650,0,1,0),(2001382670468650,3002074005702975,0,1,0),(3002074005702975,4002765340937300,0,1,0),(4002765340937300,5003456676171626,5003456676171626,0,3),(5003456676171626,6143790288976615,1140333612804989,0,0),(6143790288976615,7544016378653783,1400226089677168,0,0),(7544016378653783,9263366821538520,1719350442884737,0,0),(9263366821538520,11374572981202000,2111206159663480,0,0),(11374572981202000,13966942365260034,2592369384058034,0,0),(13966942365260034,17150136480453712,3183194115193678,0,0),(17150136480453712,21058809695511564,3908673215057852,0,0),(21058809695511564,25858305343354308,4799495647842744,0,0),(25858305343354308,31751650017173628,5893344673819320,0,0),(31751650017173628,38988141930661568,7236491913487940,0,0),(38988141930661568,47873896644213520,8885754713551952,0,0),(47873896644213520,58784796258741544,10910899614528024,0,0),(58784796258741544,72182389849384352,13397593590642808,0,0),(72182389849384352,88633417753722544,16451027904338192,0,0),(88633417753722544,108833785624138672,20200367870416128,0,0),(108833785624138672,133638002386334672,24804216762196000,0,0),(133638002386334672,164095327378274624,30457324991939952,0,0),(164095327378274624,201494155753233600,37398828374958976,0,0),(201494155753233600,247416519722813120,45922363969579520,0,0),(247416519722813120,303805011132521664,56388491409708544,0,0),(303805011132521664,373044956305402560,69239945172880896,0,0),(373044956305402560,458065319285323264,85020362979920704,0,0),(458065319285323264,562462601853776576,104397282568453312,0,0),(562462601853776576,690652981495551104,128190379641774528,0,0),(690652981495551104,848059123000501376,157406141504950272,0,0),(848059123000501376,1041339566140731008,193280443140229632,0,0),(1041339566140731008,1278670392900808192,237330826760077184,0,0),(1278670392900808192,1570091089250081024,291420696349272832,0,0),(1570091089250081024,1927929231981318912,357838142731237888,0,0),(1927929231981318912,2367321965570403328,439392733589084416,0,0),(2367321965570403328,2906856328389558784,539534362819155456,0,0),(2906856328389558784,3569355515130555392,662499186740996608,0,0),(3569355515130555392,4382844335637057536,813488820506502144,0,0),(4382844335637057536,5381734710649361408,998890375012303872,0,0),(5381734710649361408,6608281352889596928,1226546642240235520,0,0),(6608281352889596928,8114369211201643520,1506087858312046592,0,0),(8114369211201643520,9963708289585170432,1849339078383526912,0,0),(9963708289585170432,12234528685594122240,2270820396008951808,0,0),(12234528685594122240,15022889852675258368,2788361167081136128,0,0),(15022889852675258368,18446744073709551616,3423854221034293248,0,1)],gd := [(0,1000691335234325,0,0,0),(1000691335234325,2001382670468650,0,1,0),(2001382670468650,3002074005702975,0,1,0),(3002074005702975,4002765340937300,0,1,0),(4002765340937300,5003456676171626,5003456676171626,0,3),(5003456676171626,8359604716920808,3356148040749182,0,0),(8359604716920808,13966942365260028,5607337648339220,0,0),(13966942365260028,23335490808511568,9368548443251540,0,0),(23335490808511568,38988141930661552,15652651122149984,0,0),(38988141930661552,65140057420646384,26151915489984832,0,0),(65140057420646384,108833785624138576,43693728203492192,0,0),(108833785624138576,181835776053932416,73001990429793840,0,0),(181835776053932416,303805011132521344,121969235078588928,0,0),(303805011132521344,507587048006746624,203782036874225280,0,0),(507587048006746624,848059123000500352,340472074993753728,0,0),(848059123000500352,1416908250375250688,568849127374750336,0,0),(1416908250375250688,2367321965570400256,950413715195149568,0,0),(2367321965570400256,3955240776661365248,1587918811090964992,0,0),(3955240776661365248,6608281352889586688,2653040576228221440,0,0),(6608281352889586688,11040891036679118848,4432609683789532160,0,0),(11040891036679118848,18446744073709551616,7405853037030432768,0,1)],xf := false,UG := [(0,1,0,0,16615),(447,1000,4157257380965673079,4157257384587553052,16615),(447,500,8523045004414531737,8523045012198872976,16615),(1341,1000,13316353100952102983,13316353102607765459,16615),(447,250,18777616554840113231,18777616575007324805,16615),(447,200,25180775248158290354,25180775249187190700,16615),(1341,500,32847015027344387478,32847015032827467829,16615),(3129,1000,42160878559430745915,42160878583034195137,16615),(447,125,53589554194952367177,53589554281796904952,16615),(4023,1000,67706310388793774126,67706310390758770725,16615),(447,100,85219251139801649106,85219251145549773062,16615),(4917,1000,107006834876820328264,107006834892370528119,16615),(1341,250,134161938394114911474,134161938433535914758,16615),(5811,1000,168046676134278499354,168046676228879650322,16615),(3129,500,210360724573361478000,210360724789976616987,16615),(1341,200,263226578897091557093,263226579373367999999,16615),(29095,4069,329033181089713619648,329033182097811447672,16615),(11379,1498,411291524187974418705,411291526257679409304,16615),(31171,3876,514114412816674354449,514114412845370459170,16615),(21772,2565,642642999203406348825,642642999259007224109,16615),(15626,1749,803303794374482253097,803303794479871412790,16615),(18320,1953,1004129738851298077619,1004129739047125490347,16615),(737,75,1255162142991814784959,1255162143349172303403,16615),(24881,2422,1568952718446734406949,1568952719088198674939,16615),(43209,4031,1961190127625513725484,1961190128759701238489,16615),(29019,2599,2451488502304954837014,2451488504282710394332,16615),(24164,2081,3064360584458483179720,3064360587863384001751,16615),(25153,2086,3830450808091732493717,3830450813884663135887,16615),(42277,3381,4788063489102512472021,4788063498850760476585,16615),(18079,1396,5985079250547148668857,5985079266784781982186,16615),(12794,955,7481349736802858146316,7481349763593723763166,16615),(37155,2684,9351686765529434113412,9351686809341006320569,16615),(8788,615,11689608057418727393201,11689608128470339134729,16615),(31726,2153,14612010470577889259521,14612010584908975479551,16615),(59225,3901,18265014869290051886751,18265015051915973342347,16615),(55793,3570,22831266111679868443064,22831266401382723582178,16615),(54316,3379,28539082302558781117581,28539082305727355520543,16615),(10689,647,35673856948705376412933,35673856953652693575132,16615),(54822,3257,41679624661341987631998,41679624668068475365337,16615),(35996,2119,45042858642325915433731,45042858650158110430493,16615),(12676,743,46724470517435300743422,46724470525849267241495,16615),(51623,3020,47505224256452109266806,47505224265142680316144,16615),(47557,2771,49165074848589696155992,49165074857881915360908,17306),(31221,1814,50377930629035663394749,50377930638779140233306,17878),(66941,3884,50984357006981884899042,50984357016954653773492,18166),(68729,3985,51287567622003731834047,51287567632092059313182,18310),(67079,3888,51439172819180310453818,51439172829326644858596,18382),(50801,2944,51514978941028303232328,51514978951203699626081,18418),(62012,3593,51601093458225685279969,51601093468434141385467,18459)],BC := [(0,2,0,3597949003622949238,7195866185256763655,0,61541697544146647),(2,6,0,2332791551118110182,3824686520549668417,33692339609003037870617,395056828994014167),(6,10,0,1412809114437518948,1782356395972745131,89698838834020923993057,750459855974541078),(10,14,0,697888337850119455,772540470725318645,123626793492585783335877,967959169120506091),(14,18,0,310265855403326152,323834105949506139,140399891317037231959582,1073477354089125378),(18,22,0,130750189016936996,133099880737036652,147850377666600587725397,1119987908513298417),(22,26,0,53201151278591338,53617530086836473,151014755948149457627177,1139665219004687980),(26,30,1,21031852570161391,21119938061153863,152330727137458419027867,1147752895286875533),(30,32,1,12795577465903143,12845316174460749,152873079562090599182832,1149820606604365148),(32,34,1,7457927541645988,7508598401223492,153008837453236329110937,1151156163935053837),(34,35,2,5787214718436451,5829142698449028,153095785910792312241857,1151570764156655348),(35,36,2,4250493983451997,4295908637238206,153126712812808649751282,1151955066050119280),(36,37,2,3011197389709160,3060558028412115,153151458848535737112830,1152264978433670106),(37,38,2,2291141660266986,2343354423702435,153171258568524485834892,1152445056945476146),(38,39,2,1969994384001993,2023645326224596,153182671778254924880035,1152525377193639432),(39,40,2,1826331506752805,1880672544020293,153187734031144835877915,1152561306784680310),(40,41,2,1762997906465172,1817652535147189,153189991918709920467690,1152577146185979999),(41,42,2,1634822630554466,1690167931873738,153190985903646571313222,1152609192451435118),(42,43,2,1679292523945746,1673376303743881,159564126243438595480779,1152593196848466535),(43,44,2,1735818710884047,1685840289691682,164839547984016710055272,1152575370490807191),(44,45,2,1761494664086136,1691375023198342,167495708167414262940339,1152567197273022878),(45,46,2,1773652351496519,1693933962579901,168823790410725076181265,1152563305678337253),(46,47,2,1779567501659607,1695162886405654,169487832059812752481359,1152561406839834820),(47,48,2,1779242972697006,1692522583509400,169819853019048146642156,1152561279403582596)],SA := [(0,138495373135264403),(1,134137915265043439),(5,63883596621551844),(9,13485490181984986),(13,1683451552628494),(17,157524993204495),(21,12697108342766),(25,951773245264),(29,69961445875),(31,19230576272),(32,10200980391),(33,5492675322),(34,3030585917),(35,1738099425),(36,1056199452),(37,694202016),(38,547123572),(39,494401344)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,3,1024,[(0,1,3,1024,1,0)]),(true,3,512,[(0,1,3,512,5,0)]),(true,3,256,[(0,1,3,256,9,0)]),(true,3,128,[(0,1,1,64,13,0),(1,64,3,128,13,1)]),(true,51,1024,[(0,1,1,64,17,0),(1,64,51,1024,17,1)]),(true,107,1024,[(0,1,1,32,21,0),(1,32,107,1024,21,1)]),(true,55,256,[(0,1,1,16,25,0),(1,16,55,256,25,1)]),(true,157,512,[(0,1,1,8,29,0),(1,8,157,512,29,1)]),(true,223,512,[(0,1,1,8,31,0),(1,8,223,512,31,1)]),(true,529,1024,[(0,1,1,4,33,0),(1,4,529,1024,32,1)]),(true,313,512,[(0,1,1,4,34,0),(1,4,313,512,33,1)]),(true,185,256,[(0,1,1,4,35,0),(1,4,185,256,34,1)]),(true,207,256,[(0,1,1,4,36,0),(1,4,207,256,35,2)]),(true,437,512,[(0,1,1,4,37,0),(1,4,437,512,35,2)]),(true,7,8,[(0,1,1,4,37,0),(1,4,7,8,36,2)]),(true,453,512,[(0,1,1,4,37,0),(1,4,453,512,36,2)]),(true,29,32,[(0,1,1,4,38,0),(1,4,29,32,36,2)]),(true,113,128,[(0,1,1,4,38,0),(1,4,113,128,36,2)]),(true,881,1024,[(0,1,1,4,38,0),(1,4,881,1024,36,2)]),(true,435,512,[(0,1,1,4,38,0),(1,4,435,512,36,2)]),(true,27,32,[(0,1,1,4,39,0),(1,4,27,32,36,2)]),(true,861,1024,[(0,1,1,4,39,0),(1,4,861,1024,36,2)]),(true,861,1024,[(0,1,1,4,39,0),(1,4,861,1024,36,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem nb : G.BC.length = 24 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 16615 := rfl
theorem m2q : G.m2 = 18434 := rfl
end M16615_18434
namespace M18435_20309
set_option maxRecDepth 100000 in
def G : GD := { m1 := 18435,m2 := 20309,gc := [(0,908303908302208,0,0,0),(908303908302208,1816607816604416,0,1,0),(1816607816604416,2724911724906625,0,1,0),(2724911724906625,3633215633208833,0,1,0),(3633215633208833,4541519541511042,4541519541511042,0,3),(4541519541511042,12831901113332194,8290381571821152,0,0),(12831901113332194,36256077878187784,23424176764855590,0,0),(36256077878187784,102440251954830304,66184174076642520,0,0),(102440251954830304,289441269842441280,187001017887610976,0,0),(289441269842441280,817805960931694464,528364691089253184,0,0),(817805960931694464,2310681507510937088,1492875546579242624,0,0),(2310681507510937088,6528747996737782784,4218066489226845696,0,0),(6528747996737782784,18446744073709551616,11917996076971768832,0,1)],gm := [(0,908303908302208,0,0,0),(908303908302208,1816607816604416,0,1,0),(1816607816604416,2724911724906625,0,1,0),(2724911724906625,3633215633208833,0,1,0),(3633215633208833,4541519541511042,4541519541511042,0,3),(4541519541511042,7633893479800164,3092373938289122,0,0),(7633893479800164,12831901113332194,5198007633532030,0,0),(12831901113332194,21569293129126340,8737392015794146,0,0),(21569293129126340,36256077878187792,14686784749061452,0,0),(36256077878187792,60943266672664560,24687188794476768,0,0),(60943266672664560,102440251954830336,41496985282165776,0,0),(102440251954830336,172193021370744640,69752769415914304,0,0),(172193021370744640,289441269842441344,117248248471696704,0,0),(289441269842441344,486525226290258944,197083956447817600,0,0),(486525226290258944,817805960931694720,331280734641435776,0,0),(817805960931694720,1374659634475778048,556853673544083328,0,0),(1374659634475778048,2310681507510938112,936021873035160064,0,0),(2310681507510938112,3884051655586095104,1573370148075156992,0,0),(3884051655586095104,6528747996737785856,2644696341151690752,0,0),(6528747996737785856,10974249104953190400,4445501108215404544,0,0),(10974249104953190400,18446744073709551616,7472494968756361216,0,1)],gf := [(0,908303908302208,0,0,0),(908303908302208,1816607816604416,0,1,0),(1816607816604416,2724911724906625,0,1,0),(2724911724906625,3633215633208833,0,1,0),(3633215633208833,4541519541511042,4541519541511042,0,3),(4541519541511042,5590094512395075,1048574970884033,0,0),(5590094512395075,6880771154209852,1290676641814777,0,0),(6880771154209852,8469447443442492,1588676289232640,0,0),(8469447443442492,10424927437580476,1955479994137984,0,0),(10424927437580476,12831901113332196,2406973675751720,0,0),(12831901113332196,15794612208883778,2962711095551582,0,0),(15794612208883778,19441372920948112,3646760712064334,0,0),(19441372920948112,23930120983836796,4488748062888684,0,0),(23930120983836796,29455259802358608,5525138818521812,0,0),(29455259802358608,36256077878187800,6800818075829192,0,0),(36256077878187800,44627112167041920,8371034288854120,0,0),(44627112167041920,54930904193801536,10303792026759616,0,0),(54930904193801536,67613701380772304,12682797186970768,0,0),(67613701380772304,83224783598667152,15611082217894848,0,0),(83224783598667152,102440251954830368,19215468356163216,0,0),(102440251954830368,126092310088472128,23652058133641760,0,0),(126092310088472128,155205306117930816,29112996029458688,0,0),(155205306117930816,191040096182383296,35834790064452480,0,0),(191040096182383296,235148650920755200,44108554738371904,0,0),(235148650920755200,289441269842441472,54292618921686272,0,0),(289441269842441472,356269314580237696,66828044737796224,0,0),(356269314580237696,438527044123894336,82257729543656640,0,0),(438527044123894336,539776962421302016,101249918297407680,0,0),(539776962421302016,664404107032568320,124627144611266304,0,0),(664404107032568320,817805960931695232,153401853899126912,0,0),(817805960931695232,1006626212355170304,188820251423475072,0,0),(1006626212355170304,1239042486613947648,232416274258777344,0,0),(1239042486613947648,1525120511259642368,286078024645694720,0,0),(1525120511259642368,1877250053161082368,352129541901440000,0,0),(1877250053161082368,2310681507510940160,433431454349857792,0,0),(2310681507510940160,2844186377921430016,533504870410489856,0,0),(2844186377921430016,3500870252373162496,656683874451732480,0,0),(3500870252373162496,4309173484231454720,808303231858292224,0,0),(4309173484231454720,5304102916872156160,994929432640701440,0,0),(5304102916872156160,6528747996737792000,1224645079865635840,0,0),(6528747996737792000,8036146936236964864,1507398939499172864,0,0),(8036146936236964864,9891583748225411072,1855436811988446208,0,0),(9891583748225411072,12175415634445033472,2283831886219622400,0,0),(12175415634445033472,14986553179422205952,2811137544977172480,0,0),(14986553179422205952,18446744073709551616,3460190894287345664,0,1)],gd := [(0,908303908302208,0,0,0),(908303908302208,1816607816604416,0,1,0),(1816607816604416,2724911724906625,0,1,0),(2724911724906625,3633215633208833,0,1,0),(3633215633208833,4541519541511042,4541519541511042,0,3),(4541519541511042,7633893479800164,3092373938289122,0,0),(7633893479800164,12831901113332194,5198007633532030,0,0),(12831901113332194,21569293129126340,8737392015794146,0,0),(21569293129126340,36256077878187792,14686784749061452,0,0),(36256077878187792,60943266672664560,24687188794476768,0,0),(60943266672664560,102440251954830336,41496985282165776,0,0),(102440251954830336,172193021370744640,69752769415914304,0,0),(172193021370744640,289441269842441344,117248248471696704,0,0),(289441269842441344,486525226290258944,197083956447817600,0,0),(486525226290258944,817805960931694720,331280734641435776,0,0),(817805960931694720,1374659634475778048,556853673544083328,0,0),(1374659634475778048,2310681507510938112,936021873035160064,0,0),(2310681507510938112,3884051655586095104,1573370148075156992,0,0),(3884051655586095104,6528747996737785856,2644696341151690752,0,0),(6528747996737785856,10974249104953190400,4445501108215404544,0,0),(10974249104953190400,18446744073709551616,7472494968756361216,0,1)],xf := false,UG := [(0,1,0,0,18435),(447,1000,4157257380965673079,4157257384587553052,18435),(447,500,8523045004414531737,8523045012198872976,18435),(1341,1000,13316353100952102983,13316353102607765459,18435),(447,250,18777616554840113231,18777616575007324805,18435),(447,200,25180775248158290354,25180775249187190700,18435),(1341,500,32847015027344387478,32847015032827467829,18435),(3129,1000,42160878559430745915,42160878583034195137,18435),(447,125,53589554194952367177,53589554281796904952,18435),(4023,1000,67706310388793774126,67706310390758770725,18435),(447,100,85219251139801649106,85219251145549773062,18435),(4917,1000,107006834876820328264,107006834892370528119,18435),(1341,250,134161938394114911474,134161938433535914758,18435),(5811,1000,168046676134278499354,168046676228879650322,18435),(3129,500,210360724573361478000,210360724789976616987,18435),(1341,200,263226578897091557093,263226579373367999999,18435),(29095,4069,329033181089713619648,329033182097811447672,18435),(11379,1498,411291524187974418705,411291526257679409304,18435),(31171,3876,514114412816674354449,514114412845370459170,18435),(21772,2565,642642999203406348825,642642999259007224109,18435),(15626,1749,803303794374482253097,803303794479871412790,18435),(18320,1953,1004129738851298077619,1004129739047125490347,18435),(737,75,1255162142991814784959,1255162143349172303403,18435),(24881,2422,1568952718446734406949,1568952719088198674939,18435),(43209,4031,1961190127625513725484,1961190128759701238489,18435),(29019,2599,2451488502304954837014,2451488504282710394332,18435),(24164,2081,3064360584458483179720,3064360587863384001751,18435),(25153,2086,3830450808091732493717,3830450813884663135887,18435),(42277,3381,4788063489102512472021,4788063498850760476585,18435),(18079,1396,5985079250547148668857,5985079266784781982186,18435),(12794,955,7481349736802858146316,7481349763593723763166,18435),(37155,2684,9351686765529434113412,9351686809341006320569,18435),(8788,615,11689608057418727393201,11689608128470339134729,18435),(31726,2153,14612010470577889259521,14612010584908975479551,18435),(59225,3901,18265014869290051886751,18265015051915973342347,18435),(55793,3570,22831266111679868443064,22831266401382723582178,18435),(54316,3379,28539082302558781117581,28539082305727355520543,18435),(10689,647,35673856948705376412933,35673856953652693575132,18435),(67234,3973,43612752062150905756029,43612752069503463448745,18435),(60782,3551,48058529344832855210218,48058529353721932450804,18435),(63168,3671,50281419754957463627198,50281419764664674239053,18435),(66853,3876,51313475518091864785262,51313475528190094526159,18435),(11915,688,53151289660140674242623,53151289670952613507447,19202),(66686,3841,54314850641750625887581,54314850653025892579355,19765),(64369,3703,54896619596338418118135,54896619607848659414212,20047),(71209,4094,55187514322959092694618,55187514334587651629056,20189),(31022,1783,55332943632011213048162,55332943643699129829590,20260),(47471,2728,55405666705509689384348,55405666717227340263942,20296),(29953,1721,55489477787542876639703,55489477799294837408604,20337)],BC := [(0,2,0,3597935595193772031,7195842271191686836,0,61540570368499304),(2,6,0,2332800880679568330,3824703370353253589,37382890481537025028770,395048674820150805),(6,10,0,1412850732137829734,1782408590141708136,99524162090460012460800,750441612881478079),(10,14,0,697965022698725417,772623138183533639,137168476138771779483060,967930984986073686),(14,18,0,310375961115849358,323944488324153996,155778845329043908361587,1073440124504086317),(18,22,0,130892159682395993,133236740729060559,164045434069158860104987,1119942308516998973),(22,26,0,53374133065195253,53780333650966527,167556428203555099051177,1139611642124991305),(26,30,1,21195784385397970,21273522344112056,169016546658304659688800,1147701970004157288),(30,32,1,12971332201749728,13008852174907643,169618306628900562935640,1149766703365867561),(32,34,1,7645404175280625,7682028125216653,169768935004240491353617,1151099309657713240),(34,35,2,5958110280172027,5987539216898916,169865407517104671972412,1151518392811483597),(35,36,2,4426412597499371,4458550751839027,169899722052824863899270,1151901433124067465),(36,37,2,3192083689032737,3227397267316545,169927178689976613248835,1152210098748072451),(37,38,2,2285855649823727,2324253275551690,169949147207820553940940,1152436716802886863),(38,39,2,1906637166696074,1946515586389231,169965144836380790198707,1152531561559666578),(39,40,2,1741586460142028,1782172951481034,169971795297908626628632,1152572839509982248),(40,41,2,1669694770516307,1710602117208492,169974679596925011165052,1152590818801624228),(41,42,2,1548378571133826,1589876513379235,169975933805390467088467,1152621150364511072),(42,43,2,1596056546116967,1582327823189036,177050092305113401303873,1152604843170116534),(43,44,2,1640903923871678,1591756074178843,182242531623721723261580,1152590671347187143),(44,45,2,1661306131224353,1595878468229774,184843368624408506552436,1152584163485513271),(45,46,2,1671148761199302,1597865971518787,186153009375768714776549,1152581012119417721),(46,47,2,1675950011821755,1598822570505074,186807830166044845890670,1152579470829985974),(47,48,2,1675628026260973,1596571609851528,187139850942768120930840,1152579379510648519)],SA := [(0,138957450838448148),(1,134586159499491446),(5,64096945272232952),(9,13529638975958012),(13,1688882312673213),(17,158015555121089),(21,12732556997598),(25,953519733803),(29,69869737312),(31,19122697656),(32,10103903576),(33,5407169589),(34,2955019950),(35,1670278361),(36,994088526),(37,636148742),(38,459471621),(39,403732548)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,3,1024,[(0,1,3,1024,1,0)]),(true,5,1024,[(0,1,5,1024,5,0)]),(true,11,1024,[(0,1,11,1024,9,0)]),(true,11,512,[(0,1,1,64,13,0),(1,64,11,512,13,1)]),(true,47,1024,[(0,1,1,64,17,0),(1,64,47,1024,17,1)]),(true,49,512,[(0,1,1,32,21,0),(1,32,49,512,21,1)]),(true,101,512,[(0,1,1,16,25,0),(1,16,101,512,25,1)]),(true,289,1024,[(0,1,1,8,29,0),(1,8,289,1024,29,1)]),(true,411,1024,[(0,1,1,8,31,0),(1,8,411,1024,31,1)]),(true,61,128,[(0,1,1,4,33,0),(1,4,61,128,32,1)]),(true,289,512,[(0,1,1,4,34,0),(1,4,289,512,33,1)]),(true,171,256,[(0,1,1,4,35,0),(1,4,171,256,34,1)]),(true,793,1024,[(0,1,1,4,36,0),(1,4,793,1024,35,2)]),(true,849,1024,[(0,1,1,4,37,0),(1,4,849,1024,36,2)]),(true,875,1024,[(0,1,1,4,37,0),(1,4,875,1024,36,2)]),(true,111,128,[(0,1,1,4,38,0),(1,4,111,128,36,2)]),(true,455,512,[(0,1,1,4,38,0),(1,4,455,512,36,2)]),(true,885,1024,[(0,1,1,4,38,0),(1,4,885,1024,36,2)]),(true,865,1024,[(0,1,1,4,38,0),(1,4,865,1024,36,2)]),(true,855,1024,[(0,1,1,4,39,0),(1,4,855,1024,37,2)]),(true,425,512,[(0,1,1,4,39,0),(1,4,425,512,37,2)]),(true,53,64,[(0,1,1,4,39,0),(1,4,53,64,37,2)]),(true,847,1024,[(0,1,1,4,39,0),(1,4,847,1024,37,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem nb : G.BC.length = 24 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 18435 := rfl
theorem m2q : G.m2 = 20309 := rfl
end M18435_20309
namespace M20310_22213
set_option maxRecDepth 100000 in
def G : GD := { m1 := 20310,m2 := 22213,gc := [(0,830448119286433,0,0,0),(830448119286433,1660896238572867,0,1,0),(1660896238572867,2491344357859301,0,1,0),(2491344357859301,3321792477145734,0,1,0),(3321792477145734,4152240596432168,4152240596432168,0,3),(4152240596432168,11864164556833368,7711923960401200,0,0),(11864164556833368,33899384528095116,22035219971261748,0,0),(33899384528095116,96860446083561072,62961061555465956,0,0),(96860446083561072,276758594473326752,179898148389765680,0,0),(276758594473326752,790780165814773120,514021571341446368,0,0),(790780165814773120,2259489978390925824,1468709812576152704,0,0),(2259489978390925824,6456023030356145152,4196533051965219328,0,0),(6456023030356145152,18446744073709551616,11990721043353406464,0,1)],gm := [(0,830448119286433,0,0,0),(830448119286433,1660896238572867,0,1,0),(1660896238572867,2491344357859301,0,1,0),(2491344357859301,3321792477145734,0,1,0),(3321792477145734,4152240596432168,4152240596432168,0,3),(4152240596432168,7018751008237517,2866510411805349,0,0),(7018751008237517,11864164556833366,4845413548595849,0,0),(11864164556833366,20054622320469948,8190457763636582,0,0),(20054622320469948,33899384528095112,13844762207625164,0,0),(33899384528095112,57301915389884312,23402530861789200,0,0),(57301915389884312,96860446083561072,39558530693676760,0,0),(96860446083561072,163728314344666080,66867868261105008,0,0),(163728314344666080,276758594473326624,113030280128660544,0,0),(276758594473326624,467819631084759744,191061036611433120,0,0),(467819631084759744,790780165814772736,322960534730012992,0,0),(790780165814772736,1336697370300694784,545917204485922048,0,0),(1336697370300694784,2259489978390924544,922792608090229760,0,0),(2259489978390924544,3819334933905470464,1559844955514545920,0,0),(3819334933905470464,6456023030356140032,2636688096450669568,0,0),(6456023030356140032,10912955812929624064,4456932782573484032,0,0),(10912955812929624064,18446744073709551616,7533788260779927552,0,1)],gf := [(0,830448119286433,0,0,0),(830448119286433,1660896238572867,0,1,0),(1660896238572867,2491344357859301,0,1,0),(2491344357859301,3321792477145734,0,1,0),(3321792477145734,4152240596432168,4152240596432168,0,3),(4152240596432168,5122399430493777,970158834061609,0,0),(5122399430493777,6319233030010093,1196833599516316,0,0),(6319233030010093,7795703288941138,1476470258931045,0,0),(7795703288941138,9617146492398082,1821443203456944,0,0),(9617146492398082,11864164556833366,2247018064435284,0,0),(11864164556833366,14636191800019284,2772027243185918,0,0),(14636191800019284,18055895076368372,3419703276349088,0,0),(18055895076368372,22274601990962852,4218706914594480,0,0),(22274601990962852,27478997399867460,5204395408904608,0,0),(27478997399867460,33899384528095112,6420387128227652,0,0),(33899384528095112,41819876273549808,7920491745454696,0,0),(41819876273549808,51590967679237960,9771091405688152,0,0),(51590967679237960,63645045926728376,12054078247490416,0,0),(63645045926728376,78515524194083040,14870478267354664,0,0),(78515524194083040,96860446083561040,18344921889478000,0,0),(96860446083561040,119491605154607888,22631159071046848,0,0),(119491605154607888,147410468150300928,27918862995693040,0,0),(147410468150300928,181852491580266720,34442023429965792,0,0),(181852491580266720,224341792743186976,42489301162920256,0,0),(224341792743186976,276758594473326560,52416801730139584,0,0),(276758594473326560,341422428154226816,64663833680900256,0,0),(341422428154226816,421194776872459200,79772348718232384,0,0),(421194776872459200,519605700843131392,98410923970672192,0,0),(519605700843131392,641010048494586752,121404347651455360,0,0),(641010048494586752,790780165814772352,149770117320185600,0,0),(790780165814772352,975543631671040512,184763465856268160,0,0),(975543631671040512,1203476539289984768,227932907618944256,0,0),(1203476539289984768,1484665302094651136,281188762804666368,0,0),(1484665302094651136,1831552994414193152,346887692319542016,0,0),(1831552994414193152,2259489978390923520,427936983976730368,0,0),(2259489978390923520,2787413183248842240,527923204857918720,0,0),(2787413183248842240,3438684096170477568,651270912921635328,0,0),(3438684096170477568,4242122547283710464,803438451113232896,0,0),(4242122547283710464,5233282035477992448,991159488194281984,0,0),(5233282035477992448,6456023030356136960,1222740994878144512,0,0),(6456023030356136960,7964453871571607552,1508430841215470592,0,0),(7964453871571607552,9825325153602002944,1860871282030395392,0,0),(9825325153602002944,12120983551500533760,2295658397898530816,0,0),(12120983551500533760,14953015799368806400,2832032247868272640,0,0),(14953015799368806400,18446744073709551616,3493728274340745216,0,1)],gd := [(0,830448119286433,0,0,0),(830448119286433,1660896238572867,0,1,0),(1660896238572867,2491344357859301,0,1,0),(2491344357859301,3321792477145734,0,1,0),(3321792477145734,4152240596432168,4152240596432168,0,3),(4152240596432168,7018751008237517,2866510411805349,0,0),(7018751008237517,11864164556833366,4845413548595849,0,0),(11864164556833366,20054622320469948,8190457763636582,0,0),(20054622320469948,33899384528095112,13844762207625164,0,0),(33899384528095112,57301915389884312,23402530861789200,0,0),(57301915389884312,96860446083561072,39558530693676760,0,0),(96860446083561072,163728314344666080,66867868261105008,0,0),(163728314344666080,276758594473326624,113030280128660544,0,0),(276758594473326624,467819631084759744,191061036611433120,0,0),(467819631084759744,790780165814772736,322960534730012992,0,0),(790780165814772736,1336697370300694784,545917204485922048,0,0),(1336697370300694784,2259489978390924544,922792608090229760,0,0),(2259489978390924544,3819334933905470464,1559844955514545920,0,0),(3819334933905470464,6456023030356140032,2636688096450669568,0,0),(6456023030356140032,10912955812929624064,4456932782573484032,0,0),(10912955812929624064,18446744073709551616,7533788260779927552,0,1)],xf := false,UG := [(0,1,0,0,20310),(447,1000,4157257380965673079,4157257384587553052,20310),(447,500,8523045004414531737,8523045012198872976,20310),(1341,1000,13316353100952102983,13316353102607765459,20310),(447,250,18777616554840113231,18777616575007324805,20310),(447,200,25180775248158290354,25180775249187190700,20310),(1341,500,32847015027344387478,32847015032827467829,20310),(3129,1000,42160878559430745915,42160878583034195137,20310),(447,125,53589554194952367177,53589554281796904952,20310),(4023,1000,67706310388793774126,67706310390758770725,20310),(447,100,85219251139801649106,85219251145549773062,20310),(4917,1000,107006834876820328264,107006834892370528119,20310),(1341,250,134161938394114911474,134161938433535914758,20310),(5811,1000,168046676134278499354,168046676228879650322,20310),(3129,500,210360724573361478000,210360724789976616987,20310),(1341,200,263226578897091557093,263226579373367999999,20310),(29095,4069,329033181089713619648,329033182097811447672,20310),(11379,1498,411291524187974418705,411291526257679409304,20310),(31171,3876,514114412816674354449,514114412845370459170,20310),(21772,2565,642642999203406348825,642642999259007224109,20310),(15626,1749,803303794374482253097,803303794479871412790,20310),(18320,1953,1004129738851298077619,1004129739047125490347,20310),(737,75,1255162142991814784959,1255162143349172303403,20310),(24881,2422,1568952718446734406949,1568952719088198674939,20310),(43209,4031,1961190127625513725484,1961190128759701238489,20310),(29019,2599,2451488502304954837014,2451488504282710394332,20310),(24164,2081,3064360584458483179720,3064360587863384001751,20310),(25153,2086,3830450808091732493717,3830450813884663135887,20310),(42277,3381,4788063489102512472021,4788063498850760476585,20310),(18079,1396,5985079250547148668857,5985079266784781982186,20310),(12794,955,7481349736802858146316,7481349763593723763166,20310),(37155,2684,9351686765529434113412,9351686809341006320569,20310),(8788,615,11689608057418727393201,11689608128470339134729,20310),(31726,2153,14612010470577889259521,14612010584908975479551,20310),(59225,3901,18265014869290051886751,18265015051915973342347,20310),(55793,3570,22831266111679868443064,22831266401382723582178,20310),(54316,3379,28539082302558781117581,28539082305727355520543,20310),(10689,647,35673856948705376412933,35673856953652693575132,20310),(68700,4049,44592316627978149716541,44592316635657734257680,20310),(68649,3992,50014203329407851159549,50014203339014971629958,20310),(2147,124,53050455787819984412699,53050455798592189436775,20310),(25709,1480,54568585869791153576435,54568585881168631721840,20310),(11037,632,57156275619472826269429,57156275631916584010191,21155),(44646,2551,58245765982686145588015,58245765995591781766895,21694),(71429,4077,58790512639509888427088,58790512652649325466484,21965),(40773,2326,59062887547665024142479,59062887560922075197013,22101),(20725,1182,59199072343729346109433,59199072357045381036555,22169),(47067,2684,59267165011219979153376,59267165024565550870946,22203),(61193,3489,59347118543503763996247,59347118556884054773378,22243)],BC := [(0,2,0,3597924301529735278,7195822136829204416,0,61539619458816606),(2,6,0,2332808805022950551,3824717654256157751,41184968998787851904055,395041790367276553),(6,10,0,1412885983364264231,1782452772418250969,109646404478817163886505,750426196252504836),(10,14,0,698029975635751561,772693139149087293,151119385489369805717835,967907149890454827),(14,18,0,310469245082777593,324037996343842386,171622547986552937714340,1073408621759303078),(18,22,0,131012470051092936,133352718458491722,180729901553969343228810,1119903706405586123),(22,26,0,53520749835697260,53918330460875068,184597986196901152894875,1139566273314577990),(26,30,1,21334253425985996,21403312690599424,186206608016102603410605,1147658969358018193),(30,32,1,13119795413553830,13147060901951131,186869570815780815300345,1149721185406259849),(32,34,1,7803785366833860,7828614185516789,187035519058113136581270,1151051294844018285),(34,35,2,6102210258032051,6121186286589328,187141803441165559096365,1151474236480137475),(35,36,2,4574759441109828,4595790549187161,187179607984143365674260,1151856210178351734),(36,37,2,3344639083371513,3368196159388582,187209857136505306574970,1152163819593307828),(37,38,2,2352624958791532,2378998328190076,187234059992803935271785,1152411880750365987),(38,39,2,1919427932900406,1947245648104152,187253424512916584825625,1152520222314883363),(39,40,2,1714670361392750,1743258533280009,187261822133405199012420,1152571428193561551),(40,41,2,1620634262713867,1649594594652725,187265775152643502676535,1152594944613344983),(41,42,2,1471547136655616,1501156539199767,187267586732059297045770,1152632219405284119),(42,43,2,1522231920900579,1501792215963669,195061862611799266292210,1152615576862194441),(43,44,2,1557256342263733,1508758829992244,200032975363139460223122,1152604481223182729),(44,45,2,1573485429649927,1511901629994907,202532368281928529307787,1152599299953978209),(45,46,2,1581309684623800,1513399686225691,203786676456361336528554,1152596792340569323),(46,47,2,1585137643246567,1514123039140113,204413830881108184038755,1152595562636176171),(47,48,2,1584701982859293,1512149195569491,204727408178187906893880,1152595535930117780)],SA := [(0,139386705634877831),(1,135002608548004624),(5,64295353462448753),(9,13570688756764837),(13,1693936350462945),(17,158473495162602),(21,12765999429575),(25,955257611601),(29,69814483808),(31,19040288882),(33,5340108244),(34,2895744369),(35,1617238534),(36,945723029),(37,591143757),(38,402698108),(39,343073860)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,3,1024,[(0,1,3,1024,1,0)]),(true,5,1024,[(0,1,5,1024,5,0)]),(true,5,512,[(0,1,5,512,9,0)]),(true,5,256,[(0,1,1,64,13,0),(1,64,5,256,13,1)]),(true,43,1024,[(0,1,1,64,17,0),(1,64,43,1024,17,1)]),(true,45,512,[(0,1,1,32,21,0),(1,32,45,512,21,1)]),(true,187,1024,[(0,1,1,16,25,0),(1,16,187,1024,25,1)]),(true,267,1024,[(0,1,1,8,29,0),(1,8,267,1024,29,1)]),(true,95,256,[(0,1,1,8,31,0),(1,8,95,256,31,1)]),(true,113,256,[(0,1,1,4,33,0),(1,4,113,256,33,1)]),(true,537,1024,[(0,1,1,4,34,0),(1,4,537,1024,33,1)]),(true,635,1024,[(0,1,1,4,35,0),(1,4,635,1024,34,1)]),(true,375,512,[(0,1,1,4,36,0),(1,4,375,512,35,1)]),(true,407,512,[(0,1,1,4,37,0),(1,4,407,512,36,2)]),(true,53,64,[(0,1,1,4,37,0),(1,4,53,64,36,2)]),(true,27,32,[(0,1,1,4,38,0),(1,4,27,32,36,2)]),(true,893,1024,[(0,1,1,4,38,0),(1,4,893,1024,36,2)]),(true,867,1024,[(0,1,1,4,39,0),(1,4,867,1024,37,2)]),(true,425,512,[(0,1,1,4,39,0),(1,4,425,512,37,2)]),(true,841,1024,[(0,1,1,4,39,0),(1,4,841,1024,37,2)]),(true,837,1024,[(0,1,1,4,39,0),(1,4,837,1024,37,2)]),(true,835,1024,[(0,1,1,4,39,0),(1,4,835,1024,37,2)]),(true,417,512,[(0,1,1,4,39,0),(1,4,417,512,37,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem nb : G.BC.length = 24 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 20310 := rfl
theorem m2q : G.m2 = 22213 := rfl
end M20310_22213
namespace M22214_24189
set_option maxRecDepth 100000 in
def G : GD := { m1 := 22214,m2 := 24189,gc := [(0,762608792166255,0,0,0),(762608792166255,1525217584332510,0,1,0),(1525217584332510,2287826376498766,0,1,0),(2287826376498766,3050435168665021,0,1,0),(3050435168665021,3813043960831276,3813043960831276,0,3),(3813043960831276,11011660192446394,7198616231615118,0,0),(11011660192446394,31800488386573328,20788828194126934,0,0),(31800488386573328,91836384700490592,60035896313917264,0,0),(91836384700490592,265213585789375360,173377201088884768,0,0),(265213585789375360,765908265189827584,500694679400452224,0,0),(765908265189827584,2211860561140196096,1445952295950368512,0,0),(2211860561140196096,6387615024254734336,4175754463114538240,0,0),(6387615024254734336,18446744073709551616,12059129049454817280,0,1)],gm := [(0,762608792166255,0,0,0),(762608792166255,1525217584332510,0,1,0),(1525217584332510,2287826376498766,0,1,0),(2287826376498766,3050435168665021,0,1,0),(3050435168665021,3813043960831276,3813043960831276,0,3),(3813043960831276,6479810521576529,2666766560745253,0,0),(6479810521576529,11011660192446392,4531849670869863,0,0),(11011660192446392,18712994738063260,7701334545616868,0,0),(18712994738063260,31800488386573324,13087493648510064,0,0),(31800488386573324,54041112915379808,22240624528806484,0,0),(54041112915379808,91836384700490544,37795271785110736,0,0),(91836384700490544,156064912431813504,64228527731322960,0,0),(156064912431813504,265213585789375264,109148673357561760,0,0),(265213585789375264,450698654753610048,185485068964234784,0,0),(450698654753610048,765908265189827200,315209610436217152,0,0),(765908265189827200,1301569162674302208,535660897484475008,0,0),(1301569162674302208,2211860561140194560,910291398465892352,0,0),(2211860561140194560,3758791528123846656,1546930966983652096,0,0),(3758791528123846656,6387615024254729216,2628823496130882560,0,0),(6387615024254729216,10854985011219912704,4467369986965183488,0,0),(10854985011219912704,18446744073709551616,7591759062489638912,0,1)],gf := [(0,762608792166255,0,0,0),(762608792166255,1525217584332510,0,1,0),(1525217584332510,2287826376498766,0,1,0),(2287826376498766,3050435168665021,0,1,0),(3050435168665021,3813043960831276,3813043960831276,0,3),(3813043960831276,4713982979029802,900939018198526,0,0),(4713982979029802,5827794212406138,1113811233376336,0,0),(5827794212406138,7204774716675903,1376980504269765,0,0),(7204774716675903,8907105643426731,1702330926750828,0,0),(8907105643426731,11011660192446396,2104554549019665,0,0),(11011660192446396,13613475021865678,2601814829419282,0,0),(13613475021865678,16830041876708852,3216566854843174,0,0),(16830041876708852,20806613235549552,3976571358840700,0,0),(20806613235549552,25722761565605992,4916148330056440,0,0),(25722761565605992,31800488386573344,6077726820967352,0,0),(31800488386573344,39314249329152928,7513760942579584,0,0),(39314249329152928,48603347895983328,9289098566830400,0,0),(48603347895983328,60087257597622936,11483909701639608,0,0),(60087257597622936,74284564374658480,14197306777035544,0,0),(74284564374658480,91836384700490640,17551820325832160,0,0),(91836384700490640,113535316870400480,21698932169909840,0,0),(113535316870400480,140361232847980080,26825915977579600,0,0),(140361232847980080,173525526943248032,33164294095267952,0,0),(173525526943248032,214525819487095104,41000292543847072,0,0),(214525819487095104,265213585789375584,50687766302280480,0,0),(265213585789375584,327877764342905664,62664178553530080,0,0),(327877764342905664,405348119820219904,77470355477314240,0,0),(405348119820219904,501123028489206784,95774908668986880,0,0),(501123028489206784,619527456531864576,118404428042657792,0,0),(619527456531864576,765908265189828480,146380808657963904,0,0),(765908265189828480,946875662250686464,180967397060857984,0,0),(946875662250686464,1170601703247663360,223726040996976896,0,0),(1170601703247663360,1447189321974081024,276587618726417664,0,0),(1447189321974081024,1789128554849453824,341939232875372800,0,0),(1789128554849453824,2211860561140198912,422732006290745088,0,0),(2211860561140198912,2734474908841360896,522614347701161984,0,0),(2734474908841360896,3380571613984763392,646096705143402496,0,0),(3380571613984763392,4179326861010358784,798755247025595392,0,0),(4179326861010358784,5166810529587977216,987483668577618432,0,0),(5166810529587977216,6387615024254744576,1220804494666767360,0,0),(6387615024254744576,7896868960925229056,1509253936670484480,0,0),(7896868960925229056,9762726643548786688,1865857682623557632,0,0),(9762726643548786688,12069445749735516160,2306719106186729472,0,0),(12069445749735516160,14921192206284761088,2851746456549244928,0,0),(14921192206284761088,18446744073709551616,3525551867424790528,0,1)],gd := [(0,762608792166255,0,0,0),(762608792166255,1525217584332510,0,1,0),(1525217584332510,2287826376498766,0,1,0),(2287826376498766,3050435168665021,0,1,0),(3050435168665021,3813043960831276,3813043960831276,0,3),(3813043960831276,6479810521576529,2666766560745253,0,0),(6479810521576529,11011660192446392,4531849670869863,0,0),(11011660192446392,18712994738063260,7701334545616868,0,0),(18712994738063260,31800488386573324,13087493648510064,0,0),(31800488386573324,54041112915379808,22240624528806484,0,0),(54041112915379808,91836384700490544,37795271785110736,0,0),(91836384700490544,156064912431813504,64228527731322960,0,0),(156064912431813504,265213585789375264,109148673357561760,0,0),(265213585789375264,450698654753610048,185485068964234784,0,0),(450698654753610048,765908265189827200,315209610436217152,0,0),(765908265189827200,1301569162674302208,535660897484475008,0,0),(1301569162674302208,2211860561140194560,910291398465892352,0,0),(2211860561140194560,3758791528123846656,1546930966983652096,0,0),(3758791528123846656,6387615024254729216,2628823496130882560,0,0),(6387615024254729216,10854985011219912704,4467369986965183488,0,0),(10854985011219912704,18446744073709551616,7591759062489638912,0,1)],xf := false,UG := [(0,1,0,0,22214),(447,1000,4157257380965673079,4157257384587553052,22214),(447,500,8523045004414531737,8523045012198872976,22214),(1341,1000,13316353100952102983,13316353102607765459,22214),(447,250,18777616554840113231,18777616575007324805,22214),(447,200,25180775248158290354,25180775249187190700,22214),(1341,500,32847015027344387478,32847015032827467829,22214),(3129,1000,42160878559430745915,42160878583034195137,22214),(447,125,53589554194952367177,53589554281796904952,22214),(4023,1000,67706310388793774126,67706310390758770725,22214),(447,100,85219251139801649106,85219251145549773062,22214),(4917,1000,107006834876820328264,107006834892370528119,22214),(1341,250,134161938394114911474,134161938433535914758,22214),(5811,1000,168046676134278499354,168046676228879650322,22214),(3129,500,210360724573361478000,210360724789976616987,22214),(1341,200,263226578897091557093,263226579373367999999,22214),(29095,4069,329033181089713619648,329033182097811447672,22214),(11379,1498,411291524187974418705,411291526257679409304,22214),(31171,3876,514114412816674354449,514114412845370459170,22214),(21772,2565,642642999203406348825,642642999259007224109,22214),(15626,1749,803303794374482253097,803303794479871412790,22214),(18320,1953,1004129738851298077619,1004129739047125490347,22214),(737,75,1255162142991814784959,1255162143349172303403,22214),(24881,2422,1568952718446734406949,1568952719088198674939,22214),(43209,4031,1961190127625513725484,1961190128759701238489,22214),(29019,2599,2451488502304954837014,2451488504282710394332,22214),(24164,2081,3064360584458483179720,3064360587863384001751,22214),(25153,2086,3830450808091732493717,3830450813884663135887,22214),(42277,3381,4788063489102512472021,4788063498850760476585,22214),(18079,1396,5985079250547148668857,5985079266784781982186,22214),(12794,955,7481349736802858146316,7481349763593723763166,22214),(37155,2684,9351686765529434113412,9351686809341006320569,22214),(8788,615,11689608057418727393201,11689608128470339134729,22214),(31726,2153,14612010470577889259521,14612010584908975479551,22214),(59225,3901,18265014869290051886751,18265015051915973342347,22214),(55793,3570,22831266111679868443064,22831266401382723582178,22214),(54316,3379,28539082302558781117581,28539082305727355520543,22214),(10689,647,35673856948705376412933,35673856953652693575132,22214),(68700,4049,44592316627978149716541,44592316635657734257680,22214),(39398,2281,51941074723863168614531,51941074734202623246044,22214),(59854,3435,56056383362783265917393,56056383374768500110705,22214),(27715,1584,58114029969117113333314,58114029981966496202833,22214),(48504,2767,59069371380812718871176,59069371394072575562514,22214),(67594,3841,61129592257922620976924,61129592272087527241325,23138),(66104,3749,62190549969113310188571,62190549983754817264847,23675),(41282,2339,62721031116900110214989,62721031131782589195167,23945),(43456,2461,62986267704266716958368,62986267719270345829319,24080),(2561,145,63118876932663654594405,63118876947728021023819,24148),(40080,2269,63185195156943239484978,63185195172038022215468,24181),(53,3,63264144715853255995341,63264144730984284556694,24222)],BC := [(0,2,0,3597914320962851875,7195804308948374632,0,61538826080992253),(2,6,0,2332814937097707178,3824729271980204502,45045850275758145536604,395036057272661268),(6,10,0,1412914856820065660,1782489888063481777,119925196971093565834790,750413387662842115),(10,14,0,698083477833262954,772752202736991547,165286058919191648336907,967887389971792568),(14,18,0,310546129813264661,324116999288633616,187711288571661061477369,1073382550980234179),(18,22,0,131111586003967621,133450757846552275,197672410193928291430480,1119871804045161453),(22,26,0,53641462961434007,54035011077967409,201903108089672584421395,1139528819043694045),(26,30,0,21103429441251103,21181231811653311,203662530019071120798237,1147713547484238246),(30,32,1,13241898612853101,13263724957391519,204387642207782034156609,1149683642276640544),(32,34,1,7934016636972029,7952358648440843,204569147253417663625933,1151011705681960928),(34,35,2,6220666823184931,6233889723336575,204685395256561035202982,1151437827987669783),(35,36,2,4696695588415333,4711528984893142,204726743783077392657385,1151818927837674134),(36,37,2,3470026755838963,3486944676955931,204759828639552692899521,1152125671085120343),(37,38,2,2481417315071732,2500714995039151,204786300390474875354193,1152372878339669305),(38,39,2,1917810516566999,1938795335082504,204807480235813158642768,1152513820501593989),(39,40,2,1665463902909776,1687303696129436,204819467530976551606741,1152576927792241827),(40,41,2,1552389599860877,1574640368599681,204824807798297357122910,1152605204964927809),(41,42,2,1502504282479553,1524941940247674,204827194342631667811547,1152617680021124192),(42,43,2,1400078331352848,1422935511384503,204828245877537189145864,1152643287851011736),(43,44,2,1450601960947907,1427593439176054,213350402196544105202598,1152627030271474543),(44,45,2,1479614037794180,1433090557820376,218303084760245130805537,1152617826087057238),(45,46,2,1493150014276582,1435587112855585,220793262020994871182317,1152613500916001137),(46,47,2,1499653010362627,1436755672441756,222038351813545225044800,1152611414122861188),(47,48,2,1502884793859197,1437345896760135,222665507421498044803202,1152610376300534508),(48,49,2,1502351710755440,1435541438655341,222969864442634876730968,1152610398561615758)],SA := [(0,139796535621980608),(1,135400253698399698),(5,64484988193428298),(9,13609919576034500),(13,1698771575978336),(17,158913182151063),(21,12798498054143),(25,957043937980),(29,69793196729),(31,18979496384),(33,5287880573),(34,2849325717),(35,1575694716),(36,907929045),(37,556090675),(38,369579446),(39,295090514)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,3,1024,[(0,1,3,1024,1,0)]),(true,5,1024,[(0,1,5,1024,5,0)]),(true,9,1024,[(0,1,9,1024,9,0)]),(true,19,1024,[(0,1,1,64,13,0),(1,64,19,1024,13,1)]),(true,5,128,[(0,1,1,64,17,0),(1,64,5,128,17,1)]),(true,21,256,[(0,1,1,32,21,0),(1,32,21,256,21,1)]),(true,87,512,[(0,1,1,16,25,0),(1,16,87,512,25,1)]),(true,249,1024,[(0,1,1,8,29,0),(1,8,249,1024,29,1)]),(true,177,512,[(0,1,1,8,31,0),(1,8,177,512,31,1)]),(true,211,512,[(0,1,1,4,33,0),(1,4,211,512,33,1)]),(true,501,1024,[(0,1,1,4,34,0),(1,4,501,1024,33,1)]),(true,297,512,[(0,1,1,4,35,0),(1,4,297,512,34,1)]),(true,701,1024,[(0,1,1,4,36,0),(1,4,701,1024,35,1)]),(true,49,64,[(0,1,1,4,37,0),(1,4,49,64,36,2)]),(true,827,1024,[(0,1,1,4,38,0),(1,4,827,1024,36,2)]),(true,53,64,[(0,1,1,4,38,0),(1,4,53,64,37,2)]),(true,857,1024,[(0,1,1,4,38,0),(1,4,857,1024,37,2)]),(true,879,1024,[(0,1,1,4,39,0),(1,4,879,1024,37,2)]),(true,213,256,[(0,1,1,4,39,0),(1,4,213,256,37,2)]),(true,209,256,[(0,1,1,4,39,0),(1,4,209,256,37,2)]),(true,829,1024,[(0,1,1,4,39,0),(1,4,829,1024,37,2)]),(true,825,1024,[(0,1,1,4,39,0),(1,4,825,1024,37,2)]),(true,823,1024,[(0,1,1,4,39,0),(1,4,823,1024,37,2)]),(true,823,1024,[(0,1,1,4,39,0),(1,4,823,1024,37,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem blk24 : blkOK G 24 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem row24 : rowOK' G 24 = true := by decide +kernel
theorem nb : G.BC.length = 25 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23) blk24), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23) row24)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 22214 := rfl
theorem m2q : G.m2 = 24189 := rfl
end M22214_24189
namespace M24190_26192
set_option maxRecDepth 100000 in
def G : GD := { m1 := 24190,m2 := 26192,gc := [(0,704289251439735,0,0,0),(704289251439735,1408578502879470,0,1,0),(1408578502879470,2112867754319206,0,1,0),(2112867754319206,2817157005758941,0,1,0),(2817157005758941,3521446257198677,3521446257198677,0,3),(3521446257198677,10271193168127600,6749746910928923,0,0),(10271193168127600,29958545833641272,19687352665513672,0,0),(29958545833641272,87381714448857792,57423168615216520,0,0),(87381714448857792,254870982804764128,167489268355906336,0,0),(254870982804764128,743396010087273856,488525027282509728,0,0),(743396010087273856,2168303436240949760,1424907426153675904,0,0),(2168303436240949760,6324408159067676672,4156104722826726912,0,0),(6324408159067676672,18446744073709551616,12122335914641874944,0,1)],gm := [(0,704289251439735,0,0,0),(704289251439735,1408578502879470,0,1,0),(1408578502879470,2112867754319206,0,1,0),(2112867754319206,2817157005758941,0,1,0),(2817157005758941,3521446257198677,3521446257198677,0,3),(3521446257198677,6014104649810108,2492658392611431,0,0),(6014104649810108,10271193168127600,4257088518317492,0,0),(10271193168127600,17541665009158448,7270471841030848,0,0),(17541665009158448,29958545833641272,12416880824482824,0,0),(29958545833641272,51164725127164128,21206179293522856,0,0),(51164725127164128,87381714448857792,36216989321693664,0,0),(87381714448857792,149234927013570272,61853212564712480,0,0),(149234927013570272,254870982804764128,105636055791193856,0,0),(254870982804764128,435281600465817792,180410617661053664,0,0),(435281600465817792,743396010087273856,308114409621456064,0,0),(743396010087273856,1269609437252278784,526213427165004928,0,0),(1269609437252278784,2168303436240949760,898693998988670976,0,0),(2168303436240949760,3703138661122041344,1534835224881091584,0,0),(3703138661122041344,6324408159067676672,2621269497945635328,0,0),(6324408159067676672,10801145250759383040,4476737091691706368,0,0),(10801145250759383040,18446744073709551616,7645598822950168576,0,1)],gf := [(0,704289251439735,0,0,0),(704289251439735,1408578502879470,0,1,0),(1408578502879470,2112867754319206,0,1,0),(2112867754319206,2817157005758941,0,1,0),(2817157005758941,3521446257198677,3521446257198677,0,3),(3521446257198677,4362154376742588,840708119543911,0,0),(4362154376742588,5403572684841050,1041418308098462,0,0),(5403572684841050,6693618620202109,1290045935361059,0,0),(6693618620202109,8291649404181993,1598030783979884,0,0),(8291649404181993,10271193168127598,1979543763945605,0,0),(10271193168127598,12723332108540696,2452138940413098,0,0),(12723332108540696,15760893334823078,3037561226282382,0,0),(15760893334823078,19523640237679964,3762746902856886,0,0),(19523640237679964,24184703241926664,4661063004246700,0,0),(24184703241926664,29958545833641272,5773842591714608,0,0),(29958545833641272,37110832392206136,7152286558564864,0,0),(37110832392206136,45970651863078912,8859819470872776,0,0),(45970651863078912,56945659703397744,10975007840318832,0,0),(56945659703397744,70540834807252808,13595175103855064,0,0),(70540834807252808,87381714448857776,16840879641604968,0,0),(87381714448857776,108243176323122464,20861461874264688,0,0),(108243176323122464,134085091994572720,25841915671450256,0,0),(134085091994572720,166096492230822208,32011400236249488,0,0),(166096492230822208,205750276343176544,39653784112354336,0,0),(205750276343176544,254870982804764032,49120706461587488,0,0),(254870982804764032,315718739388320704,60847756583556672,0,0),(315718739388320704,391093255513146624,75374516124825920,0,0),(391093255513146624,484462641667096320,93369386153949696,0,0),(484462641667096320,600122983105679616,115660341438583296,0,0),(600122983105679616,743396010087273472,143273026981593856,0,0),(743396010087273472,920873959790271872,177477949702998400,0,0),(920873959790271872,1140722896428056448,219848936637784576,0,0),(1140722896428056448,1413058445839398400,272335549411341952,0,0),(1413058445839398400,1750411232745854464,337352786906456064,0,0),(1750411232745854464,2168303436240948736,417892203495094272,0,0),(2168303436240948736,2685962991815953408,517659555575004672,0,0),(2685962991815953408,3327208301579807232,641245309763853824,0,0),(3327208301579807232,4121544159704543232,794335858124736000,0,0),(4121544159704543232,5105519318501608448,983975158797065216,0,0),(5105519318501608448,6324408159067672576,1218888840566064128,0,0),(6324408159067672576,7834293843044469760,1509885683976797184,0,0),(7834293843044469760,9704648794870380544,1870354951825910784,0,0),(9704648794870380544,12021531246928558080,2316882452058177536,0,0),(12021531246928558080,14891544926104657920,2870013679176099840,0,0),(14891544926104657920,18446744073709551616,3555199147604893696,0,1)],gd := [(0,704289251439735,0,0,0),(704289251439735,1408578502879470,0,1,0),(1408578502879470,2112867754319206,0,1,0),(2112867754319206,2817157005758941,0,1,0),(2817157005758941,3521446257198677,3521446257198677,0,3),(3521446257198677,6014104649810108,2492658392611431,0,0),(6014104649810108,10271193168127600,4257088518317492,0,0),(10271193168127600,17541665009158448,7270471841030848,0,0),(17541665009158448,29958545833641272,12416880824482824,0,0),(29958545833641272,51164725127164128,21206179293522856,0,0),(51164725127164128,87381714448857792,36216989321693664,0,0),(87381714448857792,149234927013570272,61853212564712480,0,0),(149234927013570272,254870982804764128,105636055791193856,0,0),(254870982804764128,435281600465817792,180410617661053664,0,0),(435281600465817792,743396010087273856,308114409621456064,0,0),(743396010087273856,1269609437252278784,526213427165004928,0,0),(1269609437252278784,2168303436240949760,898693998988670976,0,0),(2168303436240949760,3703138661122041344,1534835224881091584,0,0),(3703138661122041344,6324408159067676672,2621269497945635328,0,0),(6324408159067676672,10801145250759383040,4476737091691706368,0,0),(10801145250759383040,18446744073709551616,7645598822950168576,0,1)],xf := false,UG := [(0,1,0,0,24190),(447,1000,4157257380965673079,4157257384587553052,24190),(447,500,8523045004414531737,8523045012198872976,24190),(1341,1000,13316353100952102983,13316353102607765459,24190),(447,250,18777616554840113231,18777616575007324805,24190),(447,200,25180775248158290354,25180775249187190700,24190),(1341,500,32847015027344387478,32847015032827467829,24190),(3129,1000,42160878559430745915,42160878583034195137,24190),(447,125,53589554194952367177,53589554281796904952,24190),(4023,1000,67706310388793774126,67706310390758770725,24190),(447,100,85219251139801649106,85219251145549773062,24190),(4917,1000,107006834876820328264,107006834892370528119,24190),(1341,250,134161938394114911474,134161938433535914758,24190),(5811,1000,168046676134278499354,168046676228879650322,24190),(3129,500,210360724573361478000,210360724789976616987,24190),(1341,200,263226578897091557093,263226579373367999999,24190),(29095,4069,329033181089713619648,329033182097811447672,24190),(11379,1498,411291524187974418705,411291526257679409304,24190),(31171,3876,514114412816674354449,514114412845370459170,24190),(21772,2565,642642999203406348825,642642999259007224109,24190),(15626,1749,803303794374482253097,803303794479871412790,24190),(18320,1953,1004129738851298077619,1004129739047125490347,24190),(737,75,1255162142991814784959,1255162143349172303403,24190),(24881,2422,1568952718446734406949,1568952719088198674939,24190),(43209,4031,1961190127625513725484,1961190128759701238489,24190),(29019,2599,2451488502304954837014,2451488504282710394332,24190),(24164,2081,3064360584458483179720,3064360587863384001751,24190),(25153,2086,3830450808091732493717,3830450813884663135887,24190),(42277,3381,4788063489102512472021,4788063498850760476585,24190),(18079,1396,5985079250547148668857,5985079266784781982186,24190),(12794,955,7481349736802858146316,7481349763593723763166,24190),(37155,2684,9351686765529434113412,9351686809341006320569,24190),(8788,615,11689608057418727393201,11689608128470339134729,24190),(31726,2153,14612010470577889259521,14612010584908975479551,24190),(59225,3901,18265014869290051886751,18265015051915973342347,24190),(55793,3570,22831266111679868443064,22831266401382723582178,24190),(54316,3379,28539082302558781117581,28539082305727355520543,24190),(10689,647,35673856948705376412933,35673856953652693575132,24190),(68700,4049,44592316627978149716541,44592316635657734257680,24190),(70096,4041,53897608663324614771981,53897608674432718612116,24190),(33887,1933,59108573562714180706958,59108573575991005750840,24190),(35745,2029,61714059133326972974709,61714059147753549988598,24190),(35453,2008,62923748239360643585249,62923748254335676091724,24190),(21466,1211,65164093648857991843145,65164093664873097997169,25196),(57476,3237,66152245472622530412041,66152245489106370132491,25707),(72736,4093,66646299580919999663856,66646299597640477401747,25963),(48179,2710,66893365681833540461960,66893365698672926074879,26092),(54875,3086,67016883079196344204005,67016883096095317924327,26156),(20807,1170,67078645562315916539311,67078645579244722114162,26188),(48787,2743,67153817258941456507678,67153817275906602428204,26227)],BC := [(0,2,0,3597905793960124488,7195789096170895944,0,61538131071399767),(2,6,0,2332820529803719544,3824739619004439649,49052732318485475993830,395031026149354855),(6,10,0,1412940473684956782,1782522448609989164,130592686102109316024080,750402123464992036),(10,14,0,698130834476307096,772803947198879606,179988450756445828737400,967869980634560656),(14,18,0,310614188116119803,324186211030532986,204408431300472340673545,1073359548133507660),(18,22,0,131199365898672115,133536664011811053,215255606557188670614535,1119843624926613109),(22,26,0,53748419601017109,54137270648697241,219862630070562273683115,1139495708929598074),(26,30,0,21229297726969740,21299688524444732,221778554676485523898800,1147675637542815911),(30,32,1,13349680094866251,13365663084037280,222568166458169423261760,1149650555873259069),(32,34,1,8048994974449133,8060491882120955,222765816593831540591320,1150976807606085198),(34,35,2,6325015466954473,6332203688006774,222892404995334508822450,1151405799167794598),(35,36,2,4804121485262664,4812496000597047,222937431522540771974535,1151786126201494743),(36,37,2,3580509964192138,3590547103281888,222973459316411760228655,1152092102210290625),(37,38,2,2594924303423296,2606922881303389,223002285761112843904300,1152338551101998672),(38,39,2,1909135149329725,1922924698167417,223025349578924378082145,1152510036879390107),(39,40,2,1617700897497412,1632360853975670,223041278629989962106130,1152582919648187235),(40,41,2,1490038382303146,1505115825935314,223048008546391656800940,1152614844662028183),(41,42,2,1434276763586249,1449543670317882,223050947379978089639285,1152628789011774701),(42,43,2,1336322724520892,1351954483643187,223052229120444938552130,1152653278935595572),(43,44,2,1387934589391308,1361476712715089,232330740334100982934340,1152637052537194406),(44,45,2,1411038184358856,1365629603429307,237043641724402023054060,1152629708359081874),(45,46,2,1421841745055939,1367492758587157,239404706583587488260954,1152626249780729804),(46,47,2,1427134843166524,1368413598332985,240594460962156548694942,1152624551494986325),(47,48,2,1429695599615924,1368837369296952,241184727861486333079844,1152623726910718188),(48,49,2,1429212916972555,1367293897477870,241479861370379734466300,1152623755777631763)],SA := [(0,140180456181472235),(1,135772796637575457),(5,64662815684351507),(9,13646698224315988),(13,1703306805067008),(17,159326337182310),(21,12829221763373),(25,958779179573),(29,69788917231),(31,18931690629),(33,5245180613),(34,2811289983),(35,1541710085),(36,877117268),(37,527624866),(38,342783764),(39,255543445),(40,227158009)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,1,512,[(0,1,1,512,1,0)]),(true,1,256,[(0,1,1,256,5,0)]),(true,1,128,[(0,1,1,128,9,0)]),(true,9,512,[(0,1,1,128,13,0),(1,128,9,512,13,1)]),(true,37,1024,[(0,1,1,64,17,0),(1,64,37,1024,17,1)]),(true,39,512,[(0,1,1,32,21,0),(1,32,39,512,21,1)]),(true,81,512,[(0,1,1,16,25,0),(1,16,81,512,25,1)]),(true,29,128,[(0,1,1,8,29,0),(1,8,29,128,29,1)]),(true,331,1024,[(0,1,1,8,31,0),(1,8,331,1024,31,1)]),(true,197,512,[(0,1,1,4,33,0),(1,4,197,512,33,1)]),(true,469,1024,[(0,1,1,4,34,0),(1,4,469,1024,33,1)]),(true,139,256,[(0,1,1,4,35,0),(1,4,139,256,34,1)]),(true,329,512,[(0,1,1,4,36,0),(1,4,329,512,35,1)]),(true,189,256,[(0,1,1,4,37,0),(1,4,189,256,36,2)]),(true,807,1024,[(0,1,1,4,38,0),(1,4,807,1024,37,2)]),(true,13,16,[(0,1,1,4,38,0),(1,4,13,16,37,2)]),(true,843,1024,[(0,1,1,4,39,0),(1,4,843,1024,37,2)]),(true,27,32,[(0,1,1,4,39,0),(1,4,27,32,37,2)]),(true,837,1024,[(0,1,1,4,39,0),(1,4,837,1024,37,2)]),(true,103,128,[(0,1,1,4,39,0),(1,4,103,128,37,2)]),(true,817,1024,[(0,1,1,4,39,0),(1,4,817,1024,38,2)]),(true,407,512,[(0,1,1,4,39,0),(1,4,407,512,38,2)]),(true,203,256,[(0,1,1,4,40,0),(1,4,203,256,38,2)]),(true,203,256,[(0,1,1,4,40,0),(1,4,203,256,38,2)])] }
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
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem blk22 : blkOK G 22 = true := by decide +kernel
theorem blk23 : blkOK G 23 = true := by decide +kernel
theorem blk24 : blkOK G 24 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem row22 : rowOK' G 22 = true := by decide +kernel
theorem row23 : rowOK' G 23 = true := by decide +kernel
theorem row24 : rowOK' G 24 = true := by decide +kernel
theorem nb : G.BC.length = 25 := by decide +kernel
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21) blk22) blk23) blk24), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 24 (aS _ 23 (aS _ 22 (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23) row24)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 24190 := rfl
theorem m2q : G.m2 = 26192 := rfl
end M24190_26192
namespace M26193_26353
set_option maxRecDepth 100000 in
def G : GD := { m1 := 26193,m2 := 26353,gc := [(0,699986493898590,0,0,0),(699986493898590,1399972987797180,0,1,0),(1399972987797180,2099959481695771,0,1,0),(2099959481695771,2799945975594361,0,1,0),(2799945975594361,3499932469492951,3499932469492951,0,3),(3499932469492951,10216265527805994,6716333058313043,0,0),(10216265527805994,29821170049534664,19604904521728670,0,0),(29821170049534664,87047677128478688,57226507078944024,0,0),(87047677128478688,254091240581021760,167043563452543072,0,0),(254091240581021760,741689619640411264,487598379059389504,0,0),(741689619640411264,2164984084553387264,1423294464912976000,0,0),(2164984084553387264,6319565438494222336,4154581353940835072,0,0),(6319565438494222336,18446744073709551616,12127178635215329280,0,1)],gm := [(0,699986493898590,0,0,0),(699986493898590,1399972987797180,0,1,0),(1399972987797180,2099959481695771,0,1,0),(2099959481695771,2799945975594361,0,1,0),(2799945975594361,3499932469492951,3499932469492951,0,3),(3499932469492951,5979652116781522,2479719647288571,0,0),(5979652116781522,10216265527805996,4236613411024474,0,0),(10216265527805996,17454540715123434,7238275187317438,0,0),(17454540715123434,29821170049534668,12366629334411234,0,0),(29821170049534668,50949618075755520,21128448026220852,0,0),(50949618075755520,87047677128478720,36098059052723200,0,0),(87047677128478720,148721391438055776,61673714309577056,0,0),(148721391438055776,254091240581021920,105369849142966144,0,0),(254091240581021920,434116154479994560,180024913898972640,0,0),(434116154479994560,741689619640411776,307573465160417216,0,0),(741689619640411776,1267180422118313984,525490802477902208,0,0),(1267180422118313984,2164984084553389312,897803662435075328,0,0),(2164984084553389312,3698886129043939840,1533902044490550528,0,0),(3698886129043939840,6319565438494228480,2620679309450288640,0,0),(6319565438494228480,10797009136837996544,4477443698343768064,0,0),(10797009136837996544,18446744073709551616,7649734936871555072,0,1)],gf := [(0,699986493898590,0,0,0),(699986493898590,1399972987797180,0,1,0),(1399972987797180,2099959481695771,0,1,0),(2099959481695771,2799945975594361,0,1,0),(2799945975594361,3499932469492951,3499932469492951,0,3),(3499932469492951,4336168660314342,836236190821391,0,0),(4336168660314342,5372206125284537,1036037464970195,0,0),(5372206125284537,6655783230178255,1283577104893718,0,0),(6655783230178255,8246044432030385,1590261201852130,0,0),(8246044432030385,10216265527805992,1970221095775607,0,0),(10216265527805992,12657230044652812,2440964516846820,0,0),(12657230044652812,15681412348497074,3024182303844262,0,0),(15681412348497074,19428160219579996,3746747871082922,0,0),(19428160219579996,24070115696807512,4641955477227516,0,0),(24070115696807512,29821170049534648,5751054352727136,0,0),(29821170049534648,36946319424680328,7125149375145680,0,0),(36946319424680328,45773875296077192,8827555871396864,0,0),(45773875296077192,56710592347155152,10936717051077960,0,0),(56710592347155152,70260410847076128,13549818499920976,0,0),(70260410847076128,87047677128478640,16787266281402512,0,0),(87047677128478640,107845912116228272,20798234987749632,0,0),(107845912116228272,133613453498762000,25767541382533728,0,0),(133613453498762000,165537613856199680,31924160357437680,0,0),(165537613856199680,205089389456265824,39551775600066144,0,0),(205089389456265824,254091240581021568,49001851124755744,0,0),(254091240581021568,314801066555274624,60709825974253056,0,0),(314801066555274624,390016244864366912,75215178309092288,0,0),(390016244864366912,483202528258883648,93186283394516736,0,0),(483202528258883648,598653739146107776,115451210887224128,0,0),(598653739146107776,741689619640410496,143035880494302720,0,0),(741689619640410496,918900953775013760,177211334134603264,0,0),(918900953775013760,1138453256576525696,219552302801511936,0,0),(1138453256576525696,1410463023338020864,272009766761495168,0,0),(1410463023338020864,1747463875843464704,337000852505443840,0,0),(1747463875843464704,2164984084553384448,417520208709919744,0,0),(2164984084553384448,2682262077725105152,517277993171720704,0,0),(2682262077725105152,3323132906580400640,640870828855295488,0,0),(3323132906580400640,4117126512918354432,793993606337953792,0,0),(4117126512918354432,5100828404969827328,983701892051472896,0,0),(5100828404969827328,6319565438494213120,1218737033524385792,0,0),(6319565438494213120,7829494380265628672,1509928941771415552,0,0),(7829494380265628672,9700189490437097472,1870695110171468800,0,0),(9700189490437097472,12017848353981958144,2317658863544860672,0,0),(12017848353981958144,14889263678992199680,2871415325010241536,0,0),(14889263678992199680,18446744073709551616,3557480394717351936,0,1)],gd := [(0,699986493898590,0,0,0),(699986493898590,1399972987797180,0,1,0),(1399972987797180,2099959481695771,0,1,0),(2099959481695771,2799945975594361,0,1,0),(2799945975594361,3499932469492951,3499932469492951,0,3),(3499932469492951,5979652116781522,2479719647288571,0,0),(5979652116781522,10216265527805996,4236613411024474,0,0),(10216265527805996,17454540715123434,7238275187317438,0,0),(17454540715123434,29821170049534668,12366629334411234,0,0),(29821170049534668,50949618075755520,21128448026220852,0,0),(50949618075755520,87047677128478720,36098059052723200,0,0),(87047677128478720,148721391438055776,61673714309577056,0,0),(148721391438055776,254091240581021920,105369849142966144,0,0),(254091240581021920,434116154479994560,180024913898972640,0,0),(434116154479994560,741689619640411776,307573465160417216,0,0),(741689619640411776,1267180422118313984,525490802477902208,0,0),(1267180422118313984,2164984084553389312,897803662435075328,0,0),(2164984084553389312,3698886129043939840,1533902044490550528,0,0),(3698886129043939840,6319565438494228480,2620679309450288640,0,0),(6319565438494228480,10797009136837996544,4477443698343768064,0,0),(10797009136837996544,18446744073709551616,7649734936871555072,0,1)],xf := false,UG := [(0,1,0,0,26193),(447,1000,4157257380965673079,4157257384587553052,26193),(447,500,8523045004414531737,8523045012198872976,26193),(1341,1000,13316353100952102983,13316353102607765459,26193),(447,250,18777616554840113231,18777616575007324805,26193),(447,200,25180775248158290354,25180775249187190700,26193),(1341,500,32847015027344387478,32847015032827467829,26193),(3129,1000,42160878559430745915,42160878583034195137,26193),(447,125,53589554194952367177,53589554281796904952,26193),(4023,1000,67706310388793774126,67706310390758770725,26193),(447,100,85219251139801649106,85219251145549773062,26193),(4917,1000,107006834876820328264,107006834892370528119,26193),(1341,250,134161938394114911474,134161938433535914758,26193),(5811,1000,168046676134278499354,168046676228879650322,26193),(3129,500,210360724573361478000,210360724789976616987,26193),(1341,200,263226578897091557093,263226579373367999999,26193),(29095,4069,329033181089713619648,329033182097811447672,26193),(11379,1498,411291524187974418705,411291526257679409304,26193),(31171,3876,514114412816674354449,514114412845370459170,26193),(21772,2565,642642999203406348825,642642999259007224109,26193),(15626,1749,803303794374482253097,803303794479871412790,26193),(18320,1953,1004129738851298077619,1004129739047125490347,26193),(737,75,1255162142991814784959,1255162143349172303403,26193),(24881,2422,1568952718446734406949,1568952719088198674939,26193),(43209,4031,1961190127625513725484,1961190128759701238489,26193),(29019,2599,2451488502304954837014,2451488504282710394332,26193),(24164,2081,3064360584458483179720,3064360587863384001751,26193),(25153,2086,3830450808091732493717,3830450813884663135887,26193),(42277,3381,4788063489102512472021,4788063498850760476585,26193),(18079,1396,5985079250547148668857,5985079266784781982186,26193),(12794,955,7481349736802858146316,7481349763593723763166,26193),(37155,2684,9351686765529434113412,9351686809341006320569,26193),(8788,615,11689608057418727393201,11689608128470339134729,26193),(31726,2153,14612010470577889259521,14612010584908975479551,26193),(59225,3901,18265014869290051886751,18265015051915973342347,26193),(55793,3570,22831266111679868443064,22831266401382723582178,26193),(54316,3379,28539082302558781117581,28539082305727355520543,26193),(10689,647,35673856948705376412933,35673856953652693575132,26193),(68700,4049,44592316627978149716541,44592316635657734257680,26193),(67895,3899,55740392671602313828108,55740392683457265372677,26193),(35109,1994,61414525743036475178676,61414525757328678148793,26193),(66636,3763,64592039050619797408406,64592039066366335114086,26193),(72359,4075,66180794724499887724414,66180794740997360043740,26193),(66554,3741,67302715614714578443610,67302715631751809276667,26305),(71295,4007,67376201853926438354461,67376201870999296455198,26343),(52567,2954,67463174298631571554325,67463174315746638310999,26389)],BC := [(0,2,0,3597908018884000461,7195793988920844075,0,61537370036557075),(2,6,0,2332837070536805070,3824758471995425168,53114430251128396648413,395025228243488493),(6,10,0,1412981253377042194,1782556027648246881,141406111126332318900016,750388354302205727),(10,14,0,698199994298456966,772852371515710285,194891977711692710269992,967847609286887818),(14,18,0,310712878931696054,324249461295041384,221333998207476903540163,1073328841121993618),(18,22,0,131327862022284330,133614742240288402,233079348697922608488564,1119804927050530337),(22,26,0,53906774776878659,54230177884847812,238067846127130562778543,1139449262013029268),(26,30,0,21417520874336434,21407424816771272,240142414434294601227513,1147621580907409235),(30,32,1,13503966373873619,13455586145019279,240997408191449974395522,1149605457457349471),(32,34,1,8214327864111029,8155911966365991,241211424288995582611162,1150928924510493188),(34,35,2,6471488107573892,6417583498433616,241348494550007270106930,1151362978919378437),(35,36,2,4955259873124843,4900204659906572,241397249394553337174605,1151742133197718561),(36,37,2,3736317164857805,3680591587152917,241436260386484188285349,1152046936790792960),(37,38,2,2755405858726971,2699315925063192,241467473738199699655800,1152292212796411721),(38,39,2,1965113292692520,1908853339245723,241492447302047718313014,1152489820674106366),(39,40,2,1671360947723921,1615010559111130,241512428019308871822174,1152563285257166000),(40,41,2,1528963758582892,1472592127450486,241519812572360266061137,1152598893185422875),(41,42,2,1462789421720447,1406409254741259,241523381296317882984985,1152615440778905778),(42,43,2,1417898303833816,1361516847907548,241525037167377913160730,1152626665275373363),(43,44,2,1423714012573477,1363610625545370,242558913559248801288012,1152624892652163158),(44,45,2,1423231287572778,1361880952219983,242909384909662450486575,1152624905553638226)],SA := [(0,140208918625485353),(1,135800411989494870),(5,64675907073960270),(9,13649323703041716),(13,1703599806475456),(17,159344467911024),(21,12828495296309),(25,958242613892),(29,69638465493),(31,18851598849),(33,5198529773),(34,2773828775),(35,1510442887),(36,850007804),(37,503297740),(38,320314919),(39,223121331)],np := 3,RW := [(true,1,512,[(0,1,1,512,0,0)]),(true,1,512,[(0,1,1,512,1,0)]),(true,1,256,[(0,1,1,256,5,0)]),(true,1,128,[(0,1,1,128,9,0)]),(true,1,64,[(0,1,1,128,13,0),(1,128,1,64,13,1)]),(true,17,512,[(0,1,1,64,17,0),(1,64,17,512,17,1)]),(true,9,128,[(0,1,1,32,21,0),(1,32,9,128,21,1)]),(true,75,512,[(0,1,1,16,25,0),(1,16,75,512,25,1)]),(true,215,1024,[(0,1,1,8,29,0),(1,8,215,1024,29,1)]),(true,153,512,[(0,1,1,8,31,0),(1,8,153,512,31,1)]),(true,91,256,[(0,1,1,4,33,0),(1,4,91,256,33,1)]),(true,433,1024,[(0,1,1,4,34,0),(1,4,433,1024,34,1)]),(true,513,1024,[(0,1,1,4,35,0),(1,4,513,1024,34,1)]),(true,607,1024,[(0,1,1,4,36,0),(1,4,607,1024,35,1)]),(true,715,1024,[(0,1,1,4,37,0),(1,4,715,1024,36,1)]),(true,765,1024,[(0,1,1,4,38,0),(1,4,765,1024,37,2)]),(true,99,128,[(0,1,1,4,38,0),(1,4,99,128,37,2)]),(true,403,512,[(0,1,1,4,39,0),(1,4,403,512,37,2)]),(true,815,1024,[(0,1,1,4,39,0),(1,4,815,1024,37,2)]),(true,203,256,[(0,1,1,4,39,0),(1,4,203,256,38,2)]),(true,811,1024,[(0,1,1,4,39,0),(1,4,811,1024,38,2)])] }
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
theorem pts2 : ptsOK G 2 = true := by decide +kernel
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
theorem npq : G.np = 3 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20), by rw [npq]; exact (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2), by rw [nb]; exact (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 26193 := rfl
theorem m2q : G.m2 = 26353 := rfl
end M26193_26353
theorem leaf (m : ℕ) (hm : 13248 ≤ m) (hm' : m ≤ 26353) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  rcases Nat.lt_or_ge m 14895 with h0 | h0
  · exact group_H4L M13248_14894.G M13248_14894.ok M13248_14894.lf m (by rw [M13248_14894.m1q]; omega) (by rw [M13248_14894.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 16615 with h1 | h1
  · exact group_H4L M14895_16614.G M14895_16614.ok M14895_16614.lf m (by rw [M14895_16614.m1q]; omega) (by rw [M14895_16614.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 18435 with h2 | h2
  · exact group_H4L M16615_18434.G M16615_18434.ok M16615_18434.lf m (by rw [M16615_18434.m1q]; omega) (by rw [M16615_18434.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 20310 with h3 | h3
  · exact group_H4L M18435_20309.G M18435_20309.ok M18435_20309.lf m (by rw [M18435_20309.m1q]; omega) (by rw [M18435_20309.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 22214 with h4 | h4
  · exact group_H4L M20310_22213.G M20310_22213.ok M20310_22213.lf m (by rw [M20310_22213.m1q]; omega) (by rw [M20310_22213.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 24190 with h5 | h5
  · exact group_H4L M22214_24189.G M22214_24189.ok M22214_24189.lf m (by rw [M22214_24189.m1q]; omega) (by rw [M22214_24189.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 26193 with h6 | h6
  · exact group_H4L M24190_26192.G M24190_26192.ok M24190_26192.lf m (by rw [M24190_26192.m1q]; omega) (by rw [M24190_26192.m2q]; omega) a b ha hab hτ hout
  exact group_H4L M26193_26353.G M26193_26353.ok M26193_26353.lf m (by rw [M26193_26353.m1q]; omega) (by rw [M26193_26353.m2q]; omega) a b ha hab hτ hout
end WDHPC5

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H4_R1_H3_R1.H3 := fun m hm hm' a b ha hab hτ hout =>
  WDHPC5.H4_of_C m a b (WDHPC5.leaf m hm hm' a b ha hab hτ hout)
