import OMAStatements.S_mo_243922
import Mathlib

open OMA.S_mo_243922

namespace OMA.P_mo_243922

instance (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.neg_add
  nsmul := A.nsmul
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ A.nsmul

lemma coc {G : Grp} {A : AbGrp} (w : Cocycle2 G A) (x y z : G.Carrier) :
    w.fn x y + w.fn (G.mul x y) z = w.fn y z + w.fn x (G.mul y z) := w.cocycle x y z

lemma cpadd (G A : AbGrp) (w : Cocycle2 G.toGrp A) (x y z : G.Carrier) :
    commPairing w (G.add x y) z = commPairing w x z + commPairing w y z := by
  have h1 := coc w x y z
  have h2 := coc w z x y
  have h3 := coc w x z y
  change _ + w.fn (G.add x y) z = _ + w.fn x (G.add y z) at h1
  change _ + w.fn (G.add z x) y = _ + w.fn z (G.add x y) at h2
  change _ + w.fn (G.add x z) y = _ + w.fn x (G.add z y) at h3
  rw [G.add_comm z x] at h2
  rw [G.add_comm z y] at h3
  change w.fn (G.add x y) z + -w.fn z (G.add x y) = (w.fn x z + -w.fn z x) + (w.fn y z + -w.fn z y)
  linear_combination (norm := abel) h1 + h2 - h3

lemma cpswap {G : Grp} {A : AbGrp} (w : Cocycle2 G A) (x y : G.Carrier) :
    commPairing w x y = -commPairing w y x := by
  change w.fn x y + -w.fn y x = -(w.fn y x + -w.fn x y)
  abel

lemma cpzero (G A : AbGrp) (w : Cocycle2 G.toGrp A) (x : G.Carrier) :
    commPairing w G.zero x = A.zero := by
  have h := cpadd G A w G.zero G.zero x
  rw [G.zero_add] at h
  change commPairing w G.zero x = (0 : A.Carrier)
  linear_combination (norm := abel) -h

lemma cpsmul (G A : AbGrp) (w : Cocycle2 G.toGrp A) (n : Nat) (x y : G.Carrier) :
    commPairing w (G.nsmul n x) y = A.nsmul n (commPairing w x y) := by
  induction n with
  | zero => exact cpzero G A w y
  | succ n ih =>
    change commPairing w (G.add (G.nsmul n x) x) y =
      A.add (A.nsmul n (commPairing w x y)) (commPairing w x y)
    rw [cpadd, ih]
    rfl

lemma cob_sym {G : Grp} {A : AbGrp} {w : Cocycle2 G A}
    (h : IsCoboundary2 G A w) (x y : G.Carrier) (hc : G.mul x y = G.mul y x) :
    w.fn x y = w.fn y x := by
  obtain ⟨f,h⟩ := h
  rw [h, h, hc, A.add_comm (f y) (A.neg (f (G.mul y x))), A.add_comm (f x) (A.neg (f (G.mul y x)))]
  exact (A.add_assoc _ _ _).trans ((congrArg _ (A.add_comm (f y) (f x))).trans (A.add_assoc _ _ _).symm)

lemma z2cob (A : AbGrp) (hd : IsDivisible2 A) (w : Cocycle2 Z2xZ2 A) :
    IsCoboundary2 Z2xZ2 A w ↔ commPairing w (znGen1 2 (by decide)) (znGen2 2 (by decide)) = A.zero := by
  let o := Z2xZ2.one
  let e : Z2xZ2.Carrier := ((1,0) : Fin 2 × Fin 2)
  let f : Z2xZ2.Carrier := ((0,1) : Fin 2 × Fin 2)
  let d : Z2xZ2.Carrier := ((1,1) : Fin 2 × Fin 2)
  change IsCoboundary2 Z2xZ2 A w ↔ w.fn e f + -w.fn f e = (0 : A.Carrier)
  constructor
  · intro h
    rw [cob_sym h e f (by apply Prod.ext <;> apply Fin.ext <;> decide)]
    abel
  intro h
  have hm : w.fn f e = w.fn e f := by linear_combination (norm := abel) -h
  have hz1 (x : Z2xZ2.Carrier) : w.fn o x = w.fn o o := by
    have hh := coc w o o x
    change w.fn o o + w.fn (Z2xZ2.mul Z2xZ2.one Z2xZ2.one) x = w.fn o x + w.fn o (Z2xZ2.mul Z2xZ2.one x) at hh
    rw [Z2xZ2.one_mul, Z2xZ2.one_mul] at hh
    change w.fn o o + w.fn o x = w.fn o x + w.fn o x at hh
    linear_combination (norm := abel) -hh
  have hz2 (x : Z2xZ2.Carrier) : w.fn x o = w.fn o o := by
    have hh := coc w x o o
    change w.fn x o + w.fn (Z2xZ2.mul x Z2xZ2.one) o = w.fn o o + w.fn x (Z2xZ2.mul Z2xZ2.one Z2xZ2.one) at hh
    rw [Z2xZ2.mul_one, Z2xZ2.one_mul] at hh
    change w.fn x o + w.fn x o = w.fn o o + w.fn x o at hh
    linear_combination (norm := abel) hh
  obtain ⟨b,hb⟩ := hd (A.add (w.fn e e) (w.fn o o))
  obtain ⟨c,hc⟩ := hd (A.add (w.fn f f) (w.fn o o))
  change b + b = w.fn e e + w.fn o o at hb
  change c + c = w.fn f f + w.fn o o at hc
  have he := coc w e e f
  have hf := coc w f f e
  have hed := coc w e f e
  have hfd := coc w f e f
  have hdd := coc w e f d
  have ee : Z2xZ2.mul e e = o := by apply Prod.ext <;> apply Fin.ext <;> decide
  have ff : Z2xZ2.mul f f = o := by apply Prod.ext <;> apply Fin.ext <;> decide
  have ef : Z2xZ2.mul e f = d := by apply Prod.ext <;> apply Fin.ext <;> decide
  have fe : Z2xZ2.mul f e = d := by apply Prod.ext <;> apply Fin.ext <;> decide
  have de : Z2xZ2.mul d e = f := by apply Prod.ext <;> apply Fin.ext <;> decide
  have df : Z2xZ2.mul d f = e := by apply Prod.ext <;> apply Fin.ext <;> decide
  have ed : Z2xZ2.mul e d = f := by apply Prod.ext <;> apply Fin.ext <;> decide
  have fd : Z2xZ2.mul f d = e := by apply Prod.ext <;> apply Fin.ext <;> decide
  rw [ee, ef] at he
  rw [ff, fe] at hf
  rw [ef, fe] at hed
  rw [fe, ef] at hfd
  rw [ef, fd] at hdd
  change w.fn e e + w.fn o f = w.fn e f + w.fn e d at he
  change w.fn f f + w.fn o e = w.fn f e + w.fn f d at hf
  change w.fn e f + w.fn d e = w.fn f e + w.fn e d at hed
  change w.fn f e + w.fn d f = w.fn e f + w.fn f d at hfd
  change w.fn e f + w.fn d d = w.fn f d + w.fn e e at hdd
  rw [hz1] at he hf
  rw [hm] at hf hed hfd
  let F : Z2xZ2.Carrier → A.Carrier := fun x =>
    if x.1.val = 0 then (if x.2.val = 0 then w.fn o o else c)
    else (if x.2.val = 0 then b else b+c-w.fn e f)
  have Fo : F o = w.fn o o := by simp [F, o, Z2xZ2, znSqGrp, prodGrp, AbGrp.toGrp, zModAb]
  have Fe : F e = b := by simp [F,e]
  have Ff : F f = c := by simp [F,f]
  have Fd : F d = b+c-w.fn e f := by simp [F,d]
  have om (x : Z2xZ2.Carrier) : Z2xZ2.mul o x = x := Z2xZ2.one_mul x
  have mo (x : Z2xZ2.Carrier) : Z2xZ2.mul x o = x := Z2xZ2.mul_one x
  have dd : Z2xZ2.mul d d = o := by apply Prod.ext <;> apply Fin.ext <;> decide
  have classify (x : Z2xZ2.Carrier) : x = o ∨ x = e ∨ x = f ∨ x = d := by
    rcases x with ⟨x1,x2⟩
    change Fin 2 at x1 x2
    fin_cases x1 <;> fin_cases x2
    · left; apply Prod.ext <;> apply Fin.ext <;> decide
    · right; right; left; apply Prod.ext <;> apply Fin.ext <;> decide
    · right; left; apply Prod.ext <;> apply Fin.ext <;> decide
    · right; right; right; apply Prod.ext <;> apply Fin.ext <;> decide
  refine ⟨F, ?_⟩
  intro x y
  change w.fn x y = F y + -F (Z2xZ2.mul x y) + F x
  rcases classify x with rfl|rfl|rfl|rfl <;> rcases classify y with rfl|rfl|rfl|rfl
  all_goals
    simp only [om, mo, ee, ff, ef, fe, de, df, ed, fd, dd, Fo, Fe, Ff, Fd, hz1, hz2, hm]
    first
    | (abel; done)
    | (linear_combination (norm := abel) -hb; done)
    | (linear_combination (norm := abel) -hc; done)
    | (linear_combination (norm := abel) -hb-he; done)
    | (linear_combination (norm := abel) -hb-he+hed; done)
    | (linear_combination (norm := abel) -hc-hf; done)
    | (linear_combination (norm := abel) -hc-hf+hfd; done)
    | (linear_combination (norm := abel) -hb-hc-hf+hdd; done)

lemma zn_pow (n : Nat) (hn : 0 < n) (k : Nat) (x : (znSqGrp n hn).Carrier) :
    (znSqGrp n hn).npow k x = (⟨(k*x.1.val)%n, Nat.mod_lt _ hn⟩, ⟨(k*x.2.val)%n, Nat.mod_lt _ hn⟩) := by
  induction k with
  | zero => simp [Grp.npow, znSqGrp, prodGrp, AbGrp.toGrp, zModAb]
  | succ k ih =>
    unfold Grp.npow
    rw [ih]
    apply Prod.ext <;> apply Fin.ext <;> simp [znSqGrp, prodGrp, AbGrp.toGrp, zModAb, Nat.succ_mul, Nat.mod_add_mod]

lemma hompow (G A : AbGrp) (n : Nat) (hn : 0 < n) (i : GrpHom (znSqGrp n hn) G.toGrp)
    (x : (znSqGrp n hn).Carrier) (k : Nat) : i.fn ((znSqGrp n hn).npow k x) = G.nsmul k (i.fn x) := by
  induction k with
  | zero => exact i.map_one
  | succ k ih =>
    change i.fn ((znSqGrp n hn).mul ((znSqGrp n hn).npow k x) x) = G.add (G.nsmul k (i.fn x)) (i.fn x)
    rw [i.map_mul, ih]
    rfl

lemma obstruct (G A : AbGrp) (n : Nat) (hn : 1 < n)
    (i : GrpHom (znSqGrp n (by omega)) G.toGrp)
    (h : (∃ g, G.nsmul n g = i.fn (znGen1 n hn)) ∨ (∃ g, G.nsmul n g = i.fn (znGen2 n hn)))
    (w : Cocycle2 G.toGrp A) :
    commPairing (resCocycle2 i w) (znGen1 n hn) (znGen2 n hn) = A.zero := by
  have hz (x : (znSqGrp n (by omega)).Carrier) : G.nsmul n (i.fn x) = G.zero := by
    rw [← hompow G A, zn_pow]
    simp only [Nat.mul_mod_right]
    exact i.map_one
  change commPairing w (i.fn (znGen1 n hn)) (i.fn (znGen2 n hn)) = A.zero
  have hh (g y : G.Carrier) (hy : G.nsmul n y = G.zero) :
      commPairing w (G.nsmul n g) y = A.zero := by
    have h₂ : A.nsmul n (commPairing w y g) = A.zero :=
      (cpsmul G A w n y g).symm.trans ((congrArg (fun t : G.Carrier => commPairing w t g) hy).trans (cpzero G A w g))
    calc
      _ = A.nsmul n (commPairing w g y) := cpsmul G A w n g y
      _ = n • (-commPairing w y g) := congrArg (A.nsmul n) (cpswap w g y)
      _ = -(n • commPairing w y g) := smul_neg _ _
      _ = _ := by
        change -(A.nsmul n (commPairing w y g)) = (0 : A.Carrier)
        exact (congrArg Neg.neg h₂).trans neg_zero
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩
  · exact (congrArg (fun t : G.Carrier => commPairing w t (i.fn (znGen2 n hn))) hg.symm).trans (hh g _ (hz _))
  · refine (cpswap w _ _).trans ?_
    have hx := (congrArg (fun t : G.Carrier => commPairing w t (i.fn (znGen1 n hn))) hg.symm).trans (hh g _ (hz _))
    exact (congrArg Neg.neg hx).trans neg_zero

lemma nontriv (A : AbGrp) (n : Nat) (hn : 1 < n) (a : A.Carrier) (ha : a ≠ A.zero)
    (ht : A.nsmul n a = A.zero) :
    ∃ w : Cocycle2 (znSqGrp n (by omega)) A, ¬ IsCoboundary2 _ A w := by
  change n • a = (0 : A.Carrier) at ht
  let w : Cocycle2 (znSqGrp n (by omega)) A :=
    { fn := fun x y => (x.1.val * y.2.val) • a
      cocycle := by
        intro x y z
        change Fin n × Fin n at x y z
        change (x.1.val*y.2.val) • a + (((x.1.val+y.1.val)%n)*z.2.val) • a =
          (y.1.val*z.2.val) • a + (x.1.val*((y.2.val+z.2.val)%n)) • a
        have hmod (k : Nat) : (k % n) • a = k • a := (nsmul_eq_mod_nsmul k ht).symm
        have hmod2 (k t : Nat) : (k % n) • (t • a) = k • (t • a) := by
          apply (nsmul_eq_mod_nsmul k _).symm
          rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, ht, nsmul_zero]
        simp only [mul_nsmul, hmod, hmod2]
        simp only [← mul_nsmul]
        rw [← add_nsmul, ← add_nsmul]
        congr 1
        ring }
  refine ⟨w, fun h => ha ?_⟩
  have hs := cob_sym h (znGen1 n hn) (znGen2 n hn) (by
    apply Prod.ext <;> apply Fin.ext <;> simp [znSqGrp, prodGrp, AbGrp.toGrp, zModAb, znGen1, znGen2, Nat.mod_eq_of_lt hn])
  change (1*1 : Nat) • a = (0*0 : Nat) • a at hs
  change a = (0 : A.Carrier)
  simpa using hs

lemma retract (G : Grp) (A : AbGrp) (n : Nat) (hn : 1 < n)
    (i : GrpHom (znSqGrp n (by omega)) G) (r : GrpHom G (znSqGrp n (by omega)))
    (hr : ∀ x, r.fn (i.fn x) = x) (ha : ∃ a, a ≠ A.zero ∧ A.nsmul n a = A.zero) :
    ∃ w : Cocycle2 G A, ¬ IsCoboundary2 _ A (resCocycle2 i w) := by
  obtain ⟨a,h1,h2⟩ := ha
  obtain ⟨w,hw⟩ := nontriv A n hn a h1 h2
  refine ⟨resCocycle2 r w, fun ⟨f,hf⟩ => hw ⟨f, ?_⟩⟩
  intro x y
  simpa only [resCocycle2, hr] using hf x y

lemma dyad_div : IsDivisible2 dyadicCircle := by
  intro x
  induction x using Quot.ind with
  | _ p =>
    refine ⟨Quot.mk dyadicRel (p.1,p.2+1), Quot.sound ⟨0, ?_⟩⟩
    change (p.1 * (2 : Int)^(p.2+1) + p.1 * 2^(p.2+1)) * 2^p.2 -
      p.1 * 2^((p.2+1)+(p.2+1)) = 0 * 2^_
    simp only [Int.zero_mul, Int.pow_add, Int.pow_one]
    ring

lemma dyad_tor : ∃ a : dyadicCircle.Carrier, a ≠ dyadicCircle.zero ∧ dyadicCircle.add a a = dyadicCircle.zero := by
  refine ⟨Quot.mk dyadicRel (1,1), ?_, Quot.sound ⟨1, by decide⟩⟩
  let f : DyadicCircle → AddCircle (1 : ℚ) :=
    Quot.lift (fun p => ((p.1 : ℚ) / 2^p.2 : ℚ)) (by
      intro p q ⟨c,hc⟩
      apply sub_eq_zero.mp
      rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨c, ?_⟩
      have h : (p.1 : ℚ)*2^q.2 - (q.1 : ℚ)*2^p.2 = (c : ℚ)*2^(p.2+q.2) := by exact_mod_cast hc
      rw [pow_add] at h
      rw [zsmul_eq_mul, mul_one]
      field_simp
      linear_combination -h)
  intro h
  have h' := congrArg f h
  change ((((1 : ℤ) : ℚ) / 2^(1 : Nat) : ℚ) : AddCircle (1 : ℚ)) =
    ((((0 : ℤ) : ℚ) / 2^(0 : Nat) : ℚ) : AddCircle (1 : ℚ)) at h'
  norm_num at h'
  obtain ⟨k,hk⟩ := (AddSubgroup.mem_zmultiples_iff).mp h'
  have hkr : (k : ℚ) * 2 = 1 := by simpa [zsmul_eq_mul] using congrArg (fun x : ℚ => x * 2) hk
  have hki : k*2 = 1 := by exact_mod_cast hkr
  omega

end OMA.P_mo_243922

open OMA.P_mo_243922

theorem OMA.solution : type_of% @OMA.S_mo_243922.main := by
  refine ⟨?_, z2cob, obstruct, ?_, retract, dyad_div, dyad_tor, ?_, ?_, ?_⟩
  · intro G A w w1 w2
    refine ⟨fun x => A.add_neg _ , cpadd G A w, ?_, ?_⟩
    · intro x y z
      change commPairing w x (G.add y z) = commPairing w x y + commPairing w x z
      calc
        _ = -commPairing w (G.add y z) x := cpswap w _ _
        _ = -(commPairing w y x + commPairing w z x) := congrArg Neg.neg (cpadd G A w y z x)
        _ = _ := by rw [neg_add]; exact congrArg₂ (· + ·) (cpswap w x y).symm (cpswap w x z).symm
    · rintro ⟨f,h⟩ x y
      have h1 := h x y
      have h2 := h y x
      change w1.fn x y + -w2.fn x y = f y + -f (G.add x y) + f x at h1
      change w1.fn y x + -w2.fn y x = f x + -f (G.add y x) + f y at h2
      rw [G.add_comm y x] at h2
      change w1.fn x y + -w1.fn y x = w2.fn x y + -w2.fn y x
      linear_combination (norm := abel) h1 - h2
  · intro G A i hd h w
    apply (z2cob A hd _).mpr
    apply obstruct G A 2 (by decide) i _ w
    simpa [AbGrp.nsmul, G.zero_add] using h
  · obtain ⟨a,ha,ht⟩ := dyad_tor
    apply nontriv dyadicCircle 4 (by decide) a ha
    change dyadicCircle.add (dyadicCircle.add (dyadicCircle.add (dyadicCircle.add dyadicCircle.zero a) a) a) a = dyadicCircle.zero
    rw [dyadicCircle.zero_add, ht, dyadicCircle.zero_add, ht]
  · intro i w
    apply (z2cob dyadicCircle dyad_div _).mpr
    let B : AbGrp := {
      Carrier := Z4xZ4.Carrier
      add := Z4xZ4.mul
      zero := Z4xZ4.one
      neg := Z4xZ4.inv
      add_assoc := Z4xZ4.mul_assoc
      add_comm := by
        intro a b
        apply Prod.ext <;> apply Fin.ext <;> simp [Z4xZ4, znSqGrp, prodGrp, AbGrp.toGrp, zModAb, Nat.add_comm]
      zero_add := Z4xZ4.one_mul
      add_zero := Z4xZ4.mul_one
      neg_add := Z4xZ4.inv_mul
      add_neg := Z4xZ4.mul_inv }
    apply obstruct B dyadicCircle 2 (by decide) i _ w
    left
    have h : ∀ x : Z4xZ4.Carrier, Z4xZ4.mul x x = Z4xZ4.one → ∃ y : Z4xZ4.Carrier, Z4xZ4.mul y y = x := by
      change ∀ x : Fin 4 × Fin 4, (x.1+x.1,x.2+x.2) = (0,0) → ∃ y : Fin 4 × Fin 4, (y.1+y.1,y.2+y.2) = x
      decide
    let e : Z2xZ2.Carrier := znGen1 2 (by decide)
    have he0 : Z2xZ2.mul e e = Z2xZ2.one := by apply Prod.ext <;> apply Fin.ext <;> decide
    have he : Z4xZ4.mul (i.fn e) (i.fn e) = Z4xZ4.one := (i.map_mul e e).symm.trans ((congrArg i.fn he0).trans i.map_one)
    obtain ⟨y,hy⟩ := h (i.fn e) he
    exact ⟨y, by change Z4xZ4.mul (Z4xZ4.mul Z4xZ4.one y) y = _; rw [Z4xZ4.one_mul, hy]⟩
  · let i : GrpHom Z2xZ2 Z2xZ2xZ2 := ⟨fun x => (x,(0 : Fin 2)), by intros; rfl, rfl, by intro x; apply Prod.ext; rfl; change (0 : Fin 2) = ⟨(2-0%2)%2, by decide⟩; decide⟩
    let r : GrpHom Z2xZ2xZ2 Z2xZ2 := ⟨Prod.fst, by intros; rfl, rfl, by intros; rfl⟩
    obtain ⟨w,hw⟩ := retract Z2xZ2xZ2 dyadicCircle 2 (by decide) i r (fun _ => rfl) (by
      obtain ⟨a,ha,ht⟩ := dyad_tor
      exact ⟨a,ha,by simpa [AbGrp.nsmul, dyadicCircle.zero_add] using ht⟩)
    exact ⟨i,w, fun x y h => congrArg Prod.fst h, ⟨(((0,0) : Fin 2 × Fin 2),(1 : Fin 2)), fun x h => by have hh := congrArg Prod.snd h; exact (by decide : (0 : Fin 2) ≠ 1) hh⟩, hw⟩
