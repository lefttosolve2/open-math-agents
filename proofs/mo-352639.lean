import OMAStatements.S_mo_352639
import Mathlib

-- Problem: mo-352639
-- Upstream: https://mathoverflow.net/questions/352639
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_352639
open OMA.S_mo_352639

variable {G T I : Type} {g : Grp G} {t : Grp T} (e : CentralZ2Ext G T g t)
  {v : CechCover I} (c : Cech1Cocycle g v)

lemma uniqueBit {a b : Bool} (x : T)
    (h : t.mul (e.incl a) x = t.mul (e.incl b) x) : a = b := by
  have p := congrArg (fun y => t.mul y (t.inv x)) h
  rw [t.mul_assoc, t.mul_inv, t.mul_one, t.mul_assoc, t.mul_inv, t.mul_one] at p
  cases a <;> cases b <;> simp_all [e.incl_false, e.incl_true_ne, Ne.symm e.incl_true_ne]

lemma diff (x y : T) (h : e.proj x = e.proj y) :
    ∃ a, x = t.mul (e.incl a) y := by
  obtain ⟨a, ha⟩ := e.ker_exact (t.mul x (t.inv y)) (by
    rw [e.proj_mul, e.proj_inv, h, g.mul_inv])
  exact ⟨a, by rw [← ha, t.mul_assoc, t.inv_mul, t.mul_one]⟩

lemma product (a b : Bool) (x y : T) :
    t.mul (t.mul (e.incl a) x) (t.mul (e.incl b) y) =
      t.mul (e.incl (xor a b)) (t.mul x y) := by
  rw [t.mul_assoc, ← t.mul_assoc x, ← e.incl_central, t.mul_assoc,
    ← t.mul_assoc, e.incl_mul]

lemma compareEdges (x y : I → I → T) (hp : ∀ i j, e.proj (x i j) = e.proj (y i j))
    (hd : ∀ i, x i i = y i i) :
    ∃ b : I → I → Bool, (∀ i, b i i = false) ∧
      ∀ i j, x i j = t.mul (e.incl (b i j)) (y i j) := by
  choose b hb using fun i j => diff e _ _ (hp i j)
  refine ⟨b, fun i => uniqueBit e (y i i) ?_, hb⟩
  rw [← hb, hd, e.incl_false, t.one_mul]

lemma parity : ∀ a b d f : Bool, xor a b = xor d f →
    xor (xor d b) (xor f a) = false := by decide

lemma twist : ∀ a b d f : Bool, xor (xor a b) d = f ↔ d = xor b (xor f a) := by decide

lemma criterion :
    ∃ w, IsW2Obstruction g t e c w ∧ IsZ2Cocycle v w ∧
      (Nonempty (FlagDoubleCoverLift g t e c) ↔ IsZ2Coboundary v w) := by
  let s := fun i j => e.sec (c.g i j)
  have hs : ∀ i j, e.proj (s i j) = c.g i j := fun _ _ => e.proj_sec _
  have hd : ∀ i, s i i = t.one := by intro i; unfold s; rw [c.diag, e.sec_one]
  have hw : ∀ i j k, ∃ a, v.ov3 i j k →
      t.mul (s i j) (s j k) = t.mul (e.incl a) (s i k) := by
    intro i j k
    by_cases h : v.ov3 i j k
    · obtain ⟨a, ha⟩ := diff e (t.mul (s i j) (s j k)) (s i k) (by
        rw [e.proj_mul, hs, hs, hs, c.cocycle i j k h])
      exact ⟨a, fun _ => ha⟩
    exact ⟨false, fun p => (h p).elim⟩
  choose w hw using hw
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j k h
    change _ = t.mul (t.mul (s i j) (s j k)) (t.inv (s i k))
    rw [hw i j k h, t.mul_assoc, t.mul_inv, t.mul_one]
  · intro i j k l a b d f
    have p := t.mul_assoc (s i j) (s j k) (s k l)
    rw [hw i j k f, t.mul_assoc, hw i k l b, ← t.mul_assoc, e.incl_mul,
      hw j k l a, ← t.mul_assoc (s i j), ← e.incl_central, t.mul_assoc (e.incl (w j k l)),
      hw i j l d, ← t.mul_assoc (e.incl (w j k l)), e.incl_mul] at p
    exact parity _ _ _ _ (uniqueBit e _ p)
  · have eqn (b : I → I → Bool) (i j k : I) (h : v.ov3 i j k) :
        t.mul (t.mul (e.incl (b i j)) (s i j)) (t.mul (e.incl (b j k)) (s j k)) =
        t.mul (e.incl (b i k)) (s i k) ↔ w i j k = xor (b j k) (xor (b i k) (b i j)) := by
      rw [product, hw i j k h, ← t.mul_assoc, e.incl_mul, ← twist]
      exact ⟨uniqueBit e _, fun p => by rw [p]⟩
    constructor
    · rintro ⟨L⟩
      obtain ⟨b, db, hb⟩ := compareEdges e L.gtilde s
        (fun i j => (L.proj_eq i j).trans (hs i j).symm)
        (fun i => (L.diag i).trans (hd i).symm)
      refine ⟨b, db, fun i j k h => (eqn b i j k h).mp ?_⟩
      rw [← hb, ← hb, ← hb, L.cocycle i j k h]
    · rintro ⟨b, db, hb⟩
      exact ⟨⟨fun i j => t.mul (e.incl (b i j)) (s i j),
        fun i j => by rw [e.proj_mul, e.proj_incl, g.one_mul, hs],
        fun i => by rw [db, e.incl_false, t.one_mul, hd],
        fun i j k h => (eqn b i j k h).mpr (hb i j k h)⟩⟩

lemma gauge (A B : FlagDoubleCoverLift g t e c) :
    ∃ z : Cech1Cocycle z2Grp v,
      (∀ i j, B.gtilde i j = t.mul (e.incl (z.g i j)) (A.gtilde i j)) ∧
      (LiftEquivalent g t e A B ↔ ∃ b : I → Bool, ∀ i j, z.g i j = xor (b i) (b j)) := by
  obtain ⟨z, dz, hz⟩ := compareEdges e B.gtilde A.gtilde
    (fun i j => (B.proj_eq i j).trans (A.proj_eq i j).symm)
    (fun i => (B.diag i).trans (A.diag i).symm)
  have hc : ∀ i j k, v.ov3 i j k → xor (z i j) (z j k) = z i k := by
    intro i j k h
    have p := B.cocycle i j k h
    rw [hz, hz, hz, product, A.cocycle i j k h] at p
    exact uniqueBit e _ p
  refine ⟨⟨z, dz, hc⟩, hz, ?_⟩
  change LiftEquivalent g t e A B ↔ ∃ b : I → Bool, ∀ i j, z i j = xor (b i) (b j)
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i j => uniqueBit e _ ((hz i j).symm.trans (hb i j))⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i j => by rw [hz, hb]⟩

lemma obstructed (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  rintro ⟨b, _, hb⟩
  have bit (i j k : Fin 6) (h : rp2Cover.ov3 i j k) (a : Bool)
      (p : z4Ext.incl a = z4Grp.mul
        (z4Grp.mul (z4Ext.sec (rp2EdgeVal i j)) (z4Ext.sec (rp2EdgeVal j k)))
        (z4Grp.inv (z4Ext.sec (rp2EdgeVal i k)))) :
      xor (b j k) (xor (b i k) (b i j)) = a := by
    rw [← hb i j k h]
    exact uniqueBit z4Ext z4Grp.one (congrArg (fun x => z4Grp.mul x z4Grp.one)
      ((hw i j k h).trans p.symm))
  have total : (xor (xor (xor (xor (b 1 2) (xor (b 0 2) (b 0 1)))
      (xor (b 2 3) (xor (b 0 3) (b 0 2))))
      (xor (xor (b 3 4) (xor (b 0 4) (b 0 3)))
      (xor (xor (b 4 5) (xor (b 0 5) (b 0 4)))
      (xor (b 1 5) (xor (b 0 5) (b 0 1))))))
      (xor (xor (xor (b 2 4) (xor (b 1 4) (b 1 2)))
      (xor (b 3 5) (xor (b 2 5) (b 2 3))))
      (xor (xor (b 3 4) (xor (b 1 4) (b 1 3)))
      (xor (xor (b 4 5) (xor (b 2 5) (b 2 4)))
      (xor (b 3 5) (xor (b 1 5) (b 1 3))))))) = false := by
    calc
      _ = (xor (xor (xor (xor (b 0 1) (b 0 1))
      (xor (xor (b 0 2) (b 0 2))
      (xor (b 0 3) (b 0 3))))
      (xor (xor (xor (b 0 4) (b 0 4))
      (xor (b 0 5) (b 0 5)))
      (xor (xor (b 1 2) (b 1 2))
      (xor (b 1 3) (b 1 3)))))
      (xor (xor (xor (xor (b 1 4) (b 1 4))
      (xor (b 1 5) (b 1 5)))
      (xor (xor (b 2 3) (b 2 3))
      (xor (b 2 4) (b 2 4))))
      (xor (xor (xor (b 2 5) (b 2 5))
      (xor (b 3 4) (b 3 4)))
      (xor (xor (b 3 5) (b 3 5))
      (xor (b 4 5) (b 4 5)))))) := by
        let : Std.Commutative xor := ⟨Bool.xor_comm⟩
        ac_rfl
      _ = false := by simp
  rw [bit 0 1 2 rfl false rfl,
    bit 0 2 3 rfl false rfl,
    bit 0 3 4 rfl true rfl,
    bit 0 4 5 rfl false rfl,
    bit 0 1 5 rfl false rfl,
    bit 1 2 4 rfl false rfl,
    bit 2 3 5 rfl false rfl,
    bit 1 3 4 rfl false rfl,
    bit 2 4 5 rfl false rfl,
    bit 1 3 5 rfl false rfl] at total
  exact Bool.false_ne_true total.symm

lemma bundle (L : FlagDoubleCoverLift g t e c) :
    Nonempty (PrincipalSpinBundle g t e c) :=
  ⟨⟨L.gtilde, L.proj_eq, L.diag, L.cocycle, fun _ _ _ _ => (t.mul_assoc _ _ _).symm⟩⟩

end OMA.Aux_mo_352639

open OMA.S_mo_352639 OMA.Aux_mo_352639

theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨fun _ _ _ _ e _ _ c => criterion e c, ?_, ?_, ?_⟩
  · intro G T S R B g t s r b m I v c cg
    refine ⟨fun i j => m.gs_on_SO (c.g i j), ?_, bundle m.extSO c, gauge m.extSO c⟩
    intro P
    refine ⟨⟨fun i j => m.inclSpin (P.trans i j), ?_, ?_, ?_⟩⟩
    · intro i j
      rw [m.incl_compat, P.proj_trans]
    · intro i
      rw [P.diag, m.inclSpin_one]
    · intro i j k h
      rw [← m.inclSpin_mul, P.cocycle i j k h]
  · intro G T W g t u e f hf hm I v c L
    refine ⟨⟨fun i j => f (L.gtilde i j), ?_, ?_⟩, fun _ _ => rfl⟩
    · intro i
      rw [L.diag, hf]
    · intro i j k h
      rw [← hm, L.cocycle i j k h]
  · let L : FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle :=
      ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨w, hw, _, he⟩ := criterion z4Ext witnessNonSpinCocycle
    have hn := mt he.mp (obstructed w hw)
    refine ⟨⟨L⟩, bundle z4Ext _ L, obstructed, hn, ?_⟩
    rintro ⟨P⟩
    exact hn ⟨⟨P.trans, P.proj_trans, P.diag, P.cocycle⟩⟩
