import OMAStatements.S_mo_352188
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Init

open OMA.S_mo_352188

namespace OMA.P_mo_352188

variable {R : Type} [CommRing R]

abbrev Includes (J K : RingIdeal R) : Prop := ∀ x, J.mem x → K.mem x

def quotientMap {J K : RingIdeal R} (h : Includes J K) : RingQuot J → RingQuot K :=
  Quot.lift (toQuot K) (fun _ _ e => Quot.sound (h _ e))

lemma quotientComp {J K L : RingIdeal R} (h : Includes J K) (g : Includes K L)
    (q : RingQuot J) : quotientMap g (quotientMap h q) =
      quotientMap (fun x hx => g x (h x hx)) q := by
  exact Quot.ind (β := fun v => quotientMap g (quotientMap h v) =
    quotientMap (fun x hx => g x (h x hx)) v) (fun _ => rfl) q

lemma descending (F : IdealFiltration R) {m n : Nat} (h : m ≤ n) :
    Includes (F.ideal n) (F.ideal m) := by
  induction h with
  | refl => exact fun _ hx => hx
  | @step n _ ih => exact fun x hx => ih x (F.antitone n x hx)

lemma coherent {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F))
    {m n : Nat} (h : m ≤ n) : quotientMap (descending F h) (x.1 n) = x.1 m := by
  induction h with
  | refl =>
    exact Quot.ind (β := fun q => quotientMap (descending F (Nat.le_refl m)) q = q)
      (fun _ => rfl) (x.1 m)
  | @step n h ih =>
    have hx : filtrTrans F n (x.1 (n + 1)) = x.1 n := x.2 n
    exact (quotientComp (F.antitone n) (descending F h) (x.1 (n + 1))).symm.trans
      ((congrArg (quotientMap (descending F h)) hx).trans ih)

lemma compareLevels {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F))
    {J : RingIdeal R} {m n : Nat} (hm : Includes (F.ideal m) J)
    (hn : Includes (F.ideal n) J) :
    quotientMap hm (x.1 m) = quotientMap hn (x.1 n) := by
  have hl : Includes (F.ideal (max m n)) (F.ideal m) :=
    descending F (Nat.le_max_left m n)
  have hr : Includes (F.ideal (max m n)) (F.ideal n) :=
    descending F (Nat.le_max_right m n)
  have left := (quotientComp hl hm (x.1 (max m n))).symm.trans
    (congrArg (quotientMap hm) (coherent x (Nat.le_max_left m n)))
  have right := (quotientComp hr hn (x.1 (max m n))).symm.trans
    (congrArg (quotientMap hn) (coherent x (Nat.le_max_right m n)))
  exact left.symm.trans right

def changeFiltration {M I : IdealFiltration R} (k : Nat → Nat)
    (h : ∀ n, Includes (M.ideal (k n)) (I.ideal n))
    (x : InvLimit (filtrInvSystem M)) : InvLimit (filtrInvSystem I) :=
  ⟨fun n => quotientMap (h n) (x.1 (k n)), fun n => by
    change quotientMap (I.antitone n) (quotientMap (h (n + 1)) (x.1 (k (n + 1)))) =
      quotientMap (h n) (x.1 (k n))
    exact (quotientComp (h (n + 1)) (I.antitone n) (x.1 (k (n + 1)))).trans
      (compareLevels x _ _)⟩

lemma changeBack {M I : IdealFiltration R} (k l : Nat → Nat)
    (h : ∀ n, Includes (M.ideal (k n)) (I.ideal n))
    (g : ∀ n, Includes (I.ideal (l n)) (M.ideal n))
    (x : InvLimit (filtrInvSystem M)) :
    changeFiltration l g (changeFiltration k h x) = x := by
  apply Subtype.ext
  funext n
  change quotientMap (g n) (quotientMap (h (l n)) (x.1 (k (l n)))) = x.1 n
  exact (quotientComp (h (l n)) (g n) (x.1 (k (l n)))).trans
    ((compareLevels x _ (descending M (Nat.le_refl n))).trans
      (coherent x (Nat.le_refl n)))

lemma liftLevel (n : Nat) (S : InvSystem)
    (hs : ∀ k y, ∃ z, S.trans k z = y) (y : S.obj n) :
    ∃ x : InvLimit S, invLimProj n x = y := by
  induction n generalizing S with
  | zero =>
    let seq : ∀ k, S.obj k :=
      Nat.rec (motive := S.obj) y (fun k v => Classical.choose (hs k v))
    exact ⟨⟨seq, fun k => Classical.choose_spec (hs k (seq k))⟩, rfl⟩
  | succ n ih =>
    let T : InvSystem := ⟨fun k => S.obj (k + 1), fun k => S.trans (k + 1)⟩
    obtain ⟨x, hx⟩ := ih T (fun k => hs (k + 1)) y
    let seq : ∀ k, S.obj k
      | 0 => S.trans 0 (x.1 0)
      | k + 1 => x.1 k
    refine ⟨⟨seq, ?_⟩, hx⟩
    intro k
    cases k with
    | zero => rfl
    | succ k => exact x.2 k

end OMA.P_mo_352188

open OMA.P_mo_352188

theorem OMA.solution : type_of% @OMA.S_mo_352188.main := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ M I h
    obtain ⟨h, g⟩ := h
    let k := fun n => Classical.choose (h n)
    let l := fun n => Classical.choose (g n)
    have hk : ∀ n, Includes (M.ideal (k n)) (I.ideal n) :=
      fun n => Classical.choose_spec (h n)
    have hl : ∀ n, Includes (I.ideal (l n)) (M.ideal n) :=
      fun n => Classical.choose_spec (g n)
    exact ⟨changeFiltration k hk, changeFiltration l hl, changeBack k l hk hl,
      changeBack l k hl hk⟩
  · intro S
    constructor
    · intro h n y
      obtain ⟨x, hx⟩ := h n y
      exact ⟨x.1 (n + 1), (x.2 n).trans hx⟩
    · intro h n y
      exact liftLevel n S h y
  · intro h
    obtain ⟨x, hx⟩ := h (show nonSurjSystem.obj 0 from true)
    have hf : (false : Bool) = x.1 0 := x.2 0
    have ht : x.1 0 = (true : Bool) := hx
    cases hf.trans ht
  · intro A _ M S Φ hc hs n y
    obtain ⟨v, hv⟩ := liftLevel n S hs y
    obtain ⟨x, hx⟩ := hc v
    exact ⟨x.1 n, (congrArg (invLimProj n) hx).trans hv⟩
  · intro KA A1 A0 KH H1 H0 _ _ _ _ _ _ iA qA iH qH a b c hqA hb hqH hi hq
    constructor
    · intro sA exH sa sc h
      obtain ⟨y, hy⟩ := sc (qH h)
      obtain ⟨x, hx⟩ := sA y
      have e : qH (b x) = qH h := (hq x).symm.trans (hx ▸ hy)
      obtain ⟨k, hk⟩ := exH (b x - h) (by rw [hqH, e, sub_self])
      obtain ⟨j, hj⟩ := sa k
      refine ⟨x - iA j, ?_⟩
      rw [hb, hi, hj, hk, sub_sub_cancel]
    · intro exA injH zeroH sb liftK k
      obtain ⟨x, hx⟩ := sb (iH k)
      obtain ⟨z, hz, hqz⟩ := liftK (qA x) (by rw [hq, hx, zeroH])
      obtain ⟨j, hj⟩ := exA (x - z) (by rw [hqA, hqz, sub_self])
      refine ⟨j, injH _ _ ?_⟩
      rw [← hi, hj, hb, hx, hz, sub_zero]
