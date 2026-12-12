import OMAStatements.S_mo_237790
import Mathlib

-- Problem: mo-237790
-- Upstream: https://mathoverflow.net/questions/237790
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_237790
open OMA.S_mo_237790 Form

lemma lob (T : Form → Prop) (h : satisfiesLobDerivability T) (p q : Form)
    (a : T (imp p (imp (box p) q))) (b : T (imp (imp (box p) q) p))
    (c : T (imp (box q) q)) : T q := by
  obtain ⟨k,s,_,m,d,f,g⟩ := h
  have comp : ∀ {x y z}, T (imp x y) → T (imp y z) → T (imp x z) := by
    intro x y z u v
    exact m _ _ (m _ _ (s x y z) (m _ _ (k _ _) v)) u
  have e := m _ _ (f _ _) (d _ a)
  have i := comp e (f _ _)
  have j := m _ _ (m _ _ (s _ _ _) i) (g p)
  have l := comp j c
  exact m _ _ l (d _ (m _ _ b l))

lemma closed {A : Form → Prop} (h : ∀ p, axK4 p → A p) :
    satisfiesLobDerivability (Prov true A) :=
  ⟨fun _ _ => .pl1, fun _ _ _ => .pl2, fun _ => .pl3,
   fun _ _ => Prov.mp, fun _ => Prov.nec_rule rfl,
   fun x y => .ax_rule (h _ (.inl ⟨x,y,rfl⟩)),
   fun x => .ax_rule (h _ (.inr ⟨x,rfl⟩))⟩

lemma liftProof {A T : Form → Prop} (h : satisfiesLobDerivability T)
    (a : ∀ p, A p → T p) (p) (hp : Prov true A p) : T p := by
  obtain ⟨k,s,r,m,d,_⟩ := h
  induction hp with
  | ax_rule u => exact a _ u
  | pl1 => exact k _ _
  | pl2 => exact s _ _ _
  | pl3 => exact r _
  | mp _ _ u v => exact m _ _ u v
  | nec_rule _ _ u => exact d _ u

variable {W : Type}
def val (B : (W → Prop) → W → Prop) (V : Nat → W → Prop) : Form → W → Prop
  | bot, _ => False
  | atom i, w => V i w
  | imp p q, w => val B V p w → val B V q w
  | box p, w => B (val B V p) w

lemma sound {A : Form → Prop} {n : Bool} (B : (W → Prop) → W → Prop)
    (V : Nat → W → Prop) (D : W → Prop)
    (a : ∀ p, A p → ∀ w, D w → val B V p w)
    (b : n = true → ∀ P : W → Prop, (∀ w, D w → P w) → ∀ w, D w → B P w)
    {p} (hp : Prov n A p) : ∀ w, D w → val B V p w := by
  induction hp with
  | ax_rule u => exact a _ u
  | pl1 => exact fun _ _ x _ => x
  | pl2 => exact fun _ _ x y z => x z (y z)
  | pl3 => exact fun _ _ x => Classical.byContradiction x
  | mp _ _ u v => exact fun w h => u w h (v w h)
  | nec_rule e _ u => exact b e _ u

def below (P : Nat → Prop) (w : Nat) := ∀ j < w, P j
def zeroV (_ _ : Nat) := False

lemma depth (n w : Nat) : val below zeroV (boxIter n bot) w ↔ w < n := by
  induction n generalizing w with
  | zero => simp [boxIter,val]
  | succ n ih =>
    simp only [boxIter,val,below,ih]
    constructor
    · intro h
      by_contra! e
      exact Nat.lt_irrefl n (h n (by omega))
    · intros
      omega

lemma glSound (p) (a : axGL p) (w : Nat) : val below zeroV p w := by
  rcases a with ⟨x,y,rfl⟩ | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact fun f g j h => f j h (g j h)
  · exact fun f j h k l => f k (lt_trans l h)
  · simp only [val,below]
    intro f j hj
    induction j using Nat.strong_induction_on with
    | h j ih => exact f j hj fun k hk => ih k hk (lt_trans hk hj)

lemma strict (n : Nat) : ¬ Prov true (axGLn (n+1)) (boxIter n bot) := by
  intro h
  apply Nat.lt_irrefl n
  apply (depth n n).mp
  refine sound below zeroV (fun w => w ≤ n) ?_ ?_ h n le_rfl
  · rintro p (a|rfl) w hw
    · exact glSound p a w
    · exact (depth _ _).mpr (by omega)
  · exact fun _ _ f _ hw _ hj => f _ (le_trans (Nat.le_of_lt hj) hw)

lemma reflSound {p} (h : Prov true axK4 p) :
    val (fun P => P) zeroV p 0 := by
  refine sound _ _ (fun _ => True) ?_ (fun _ _ f => f) h 0 trivial
  rintro _ (⟨x,y,rfl⟩|⟨x,rfl⟩) _ _
  · exact fun f => f
  · exact fun f => f

end OMA.Aux_mo_237790

open OMA.S_mo_237790 OMA.Aux_mo_237790

theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  have inc : ∀ p, axK4 p → axGL p := by
    rintro p (a|a)
    · exact .inl a
    · exact .inr (.inl a)
  have cn := fun n : Nat => closed (A := axGLn n) (fun p a => .inl (inc p a))
  have extn := fun n : Nat => liftProof (A := axGL) (cn n)
    (fun _ a => .ax_rule (.inl a))
  have cons : ∀ n : Nat, ¬ Prov true (axGLn (n+1)) Form.bot := by
    intro n h
    apply strict n
    suffices ∀ m, Prov true (axGLn (n+1)) (boxIter m Form.bot) from this n
    intro m
    induction m with
    | zero => exact h
    | succ _ ih => exact .nec_rule rfl ih
  refine ⟨lob, fun T h p => lob T h p Form.bot,
    ⟨closed (fun _ a => a), ?_⟩, ?_, ?_, ?_, ?_, ?_,
    closed inc, fun h => cons 0 (extn 1 _ h), ?_⟩
  · intro T h
    apply liftProof h
    rintro _ (⟨x,y,rfl⟩|⟨x,rfl⟩)
    · exact h.2.2.2.2.2.1 x y
    · exact h.2.2.2.2.2.2 x
  · intro h
    have u := sound (W := Bool) (fun P w => P (!w)) (fun _ w => w = true)
      (fun _ => True) (A := isAxiomK)
      (by rintro _ ⟨x,y,rfl⟩ _ _; exact fun f => f)
      (fun _ _ f w _ => f (!w) trivial) h false trivial
    exact Bool.false_ne_true (u rfl)
  · intro h
    have u := sound (W := Bool) (fun P _ => ∃ w, P w)
      (fun i w => i = 0 ∧ w = true) (fun _ => True) (A := isAxiom4)
      (by rintro _ ⟨x,rfl⟩ _ _; exact fun f => ⟨true,f⟩)
      (fun _ _ f _ _ => ⟨true,f true trivial⟩) h true trivial
    obtain ⟨w,hw⟩ := u ⟨false,fun a => (Bool.false_ne_true a.2).elim⟩
      ⟨true,rfl,rfl⟩
    exact Nat.one_ne_zero hw.1
  · intro h
    refine sound (fun _ _ => False) zeroV (fun _ => True) ?_ ?_ h 0 trivial
    · rintro _ (⟨x,y,rfl⟩|⟨x,rfl⟩) _ _ <;> exact fun f => f.elim
    · intro e
      cases e
  · exact fun h => reflSound h (fun x => x)
  · exact fun h => reflSound h (fun x => x)
  · intro n
    refine ⟨cn _, cons n, extn _, liftProof (cn n) ?_, .ax_rule (.inr rfl),
      strict n, fun h => strict n (extn _ _ h)⟩
    rintro p (a|rfl)
    · exact .ax_rule (.inl a)
    · exact .nec_rule rfl (.ax_rule (.inr rfl))
