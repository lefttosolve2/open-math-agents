import OMAStatements.S_mo_237790
import Mathlib.Tactic

open OMA.S_mo_237790 Form

namespace OMA.P_mo_237790

theorem lob {T : Form → Prop} (h : satisfiesLobDerivability T) (p q : Form)
    (f : T (imp p (imp (box p) q))) (g : T (imp (imp (box p) q) p))
    (r : T (imp (box q) q)) : T q := by
  obtain ⟨k, s, _, mp, nec, distr, four⟩ := h
  have comp {a b c : Form} (ab : T (imp a b)) (bc : T (imp b c)) : T (imp a c) :=
    mp _ _ (mp _ _ (s a b c) (mp _ _ (k (imp b c) a) bc)) ab
  have lifted := mp _ _ (distr p (imp (box p) q)) (nec _ f)
  have step := comp lifted (distr (box p) q)
  have pq := mp _ _ (mp _ _ (s (box p) (box (box p)) (box q)) step) (four p)
  have hp := mp _ _ g (comp pq r)
  exact mp _ _ (comp pq r) (nec _ hp)

theorem deriv {ax : Form → Prop} (hk : ∀ f, isAxiomK f → ax f)
    (h4 : ∀ f, isAxiom4 f → ax f) : satisfiesLobDerivability (Prov true ax) :=
  ⟨fun _ _ => .pl1, fun _ _ _ => .pl2, fun _ => .pl3, fun _ _ => .mp,
    fun _ => .nec_rule rfl, fun a b => .ax_rule (hk _ ⟨a, b, rfl⟩),
    fun a => .ax_rule (h4 _ ⟨a, rfl⟩)⟩

theorem transfer {ax : Form → Prop} {T : Form → Prop} (h : satisfiesLobDerivability T)
    (ha : ∀ f, ax f → T f) {p : Form} (hp : Prov true ax p) : T p := by
  obtain ⟨k, s, dn, mp, nec, _, _⟩ := h
  induction hp with
  | ax_rule ha' => exact ha _ ha'
  | pl1 => exact k _ _
  | pl2 => exact s _ _ _
  | pl3 => exact dn _
  | mp _ _ i j => exact mp _ _ i j
  | nec_rule _ _ i => exact nec _ i

def eval (B : (Nat → Prop) → Nat → Prop) (V : Nat → Nat → Prop) : Form → Nat → Prop
  | bot => fun _ => False
  | atom a => V a
  | imp a b => fun w => eval B V a w → eval B V b w
  | box a => B (eval B V a)

theorem sound {B : (Nat → Prop) → Nat → Prop} {V : Nat → Nat → Prop}
    {ax : Form → Prop} {nec : Bool}
    (ha : ∀ f, ax f → ∀ w, eval B V f w)
    (hn : nec = true → ∀ f, (∀ w, f w) → ∀ w, B f w)
    {p : Form} (hp : Prov nec ax p) : ∀ w, eval B V p w := by
  classical
  induction hp with
  | ax_rule h => exact ha _ h
  | pl1 => intro w; simp only [eval]; tauto
  | pl2 => intro w; simp only [eval]; tauto
  | pl3 => intro w; simp only [eval]; tauto
  | mp _ _ i j => exact fun w => i w (j w)
  | nec_rule h _ i => exact hn h _ i

def kr (R : Nat → Nat → Prop) (f : Nat → Prop) (w : Nat) : Prop := ∀ v, R w v → f v

theorem validK {R : Nat → Nat → Prop} {V : Nat → Nat → Prop} {f : Form}
    (h : isAxiomK f) : ∀ w, eval (kr R) V f w := by
  obtain ⟨a, b, rfl⟩ := h
  exact fun w hab ha v hv => hab v hv (ha v hv)

theorem valid4 {B V} {f : Form} (cl : ∀ a w, B a w → B (B a) w)
    (h : isAxiom4 f) : ∀ w, eval B V f w := by
  obtain ⟨a, rfl⟩ := h
  exact fun w => cl (eval B V a) w

theorem kr4 {R : Nat → Nat → Prop} (tr : ∀ {x y z}, R x y → R y z → R x z)
    (a : Nat → Prop) (w : Nat) (ha : kr R a w) : kr R (kr R a) w :=
  fun y hy z hz => ha z (tr hy hz)

def frame (n w v : Nat) : Prop := v < w ∧ w ≤ n

theorem frameGL {n : Nat} {V : Nat → Nat → Prop} {f : Form}
    (h : axGL f) : ∀ w, eval (kr (frame n)) V f w := by
  rcases h with hk | h4 | ⟨a, rfl⟩
  · exact validK hk
  · exact valid4 (kr4 (fun h₁ h₂ => ⟨Nat.lt_trans h₂.1 h₁.1, h₁.2⟩)) h4
  · intro w hw v hv
    induction v using Nat.strong_induction_on with
    | h v ih =>
      apply hw v hv
      intro u hu
      exact ih u hu.1 ⟨Nat.lt_trans hu.1 hv.1, hv.2⟩

theorem depth {n w : Nat} (V : Nat → Nat → Prop) (hw : w ≤ n) (k : Nat) :
    eval (kr (frame n)) V (boxIter k bot) w ↔ w < k := by
  induction k generalizing w with
  | zero => simp [boxIter, eval]
  | succ k ih =>
    change (∀ v, frame n w v → eval (kr (frame n)) V (boxIter k bot) v) ↔ w < k + 1
    constructor
    · intro h
      by_contra he
      have hkw : k < w := by omega
      exact (Nat.lt_irrefl k) ((ih (by omega)).mp (h k ⟨hkw, hw⟩))
    · intro h v hv
      have hlt := hv.1
      exact (ih (by omega)).mpr (by omega)

theorem validBound {n : Nat} {V : Nat → Nat → Prop} {f : Form}
    (h : axGLn (n+1) f) : ∀ w, eval (kr (frame n)) V f w := by
  rcases h with h | rfl
  · exact frameGL h
  · intro w
    by_cases hw : w ≤ n
    · exact (depth V hw _).mpr (by omega)
    · exact fun v hv => (hw hv.2).elim

end OMA.P_mo_237790

open OMA.P_mo_237790

theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  have dk : satisfiesLobDerivability (Prov true axK4) := deriv (fun _ => Or.inl) (fun _ => Or.inr)
  refine ⟨fun _ h => lob h, fun _ h a => lob h a bot, ⟨dk, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T h p hp
    apply transfer h (hp := hp)
    rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩)
    · exact h.2.2.2.2.2.1 a b
    · exact h.2.2.2.2.2.2 a
  · intro hp
    have h := sound (B := kr (fun w v => v = w + 1)) (V := fun _ w => w = 1)
      (fun _ => validK) (fun _ _ hf _ v _ => hf v) hp 0
    exact (by decide : ¬ (2 = 1)) (h (fun v hv => hv) 1 rfl 2 rfl)
  · let B (f : Nat → Prop) (_ : Nat) := f 0 ↔ f 1
    intro hp
    have h := sound (B := B) (V := fun a w => a = 1 ∧ w = 1)
      (fun _ => valid4 (fun _ _ _ => Iff.rfl))
      (fun _ _ hf _ => ⟨fun _ => hf 1, fun _ => hf 0⟩) hp 0
    have hn : ¬ eval B (fun a w => a = 1 ∧ w = 1) (atom 1) 0 := by simp [eval]
    exact hn ((h (by simp [eval, B]) (by simp [eval, B])).mpr (by simp [eval]))
  · intro hp
    exact sound (B := fun _ _ => False) (V := fun _ _ => False)
      (by rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩) <;> simp [eval])
      (by intro h; cases h) hp 0
  · intro hp
    exact sound (B := id) (V := fun _ _ => False)
      (by rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩) <;> intro w <;> simp [eval])
      (fun _ _ hf => hf) hp 0 (by simp [eval])
  · intro hp
    exact sound (B := id) (V := fun _ _ => False)
      (by rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩) <;> intro w <;> simp [eval])
      (fun _ _ hf => hf) hp 0 (by simp [eval])
  · have dg : satisfiesLobDerivability (Prov true axGL) := deriv (fun _ => Or.inl)
      (fun _ h => Or.inr (Or.inl h))
    have db (k : Nat) : satisfiesLobDerivability (Prov true (axGLn k)) :=
      deriv (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h)))
    refine ⟨dg, fun hp => sound (V := fun _ _ => False) (fun _ => frameGL (n := 0))
      (fun _ _ hf _ v _ => hf v) hp 0, fun n => ⟨db _, ?_, ?_, ?_, .ax_rule (Or.inr rfl), ?_, ?_⟩⟩
    · exact fun hp => sound (V := fun _ _ => False) (fun _ => validBound (n := n))
        (fun _ _ hf _ v _ => hf v) hp 0
    · exact fun _ hp => transfer (db _) (fun _ h => .ax_rule (Or.inl h)) hp
    · intro p hp
      apply transfer (db n) (hp := hp)
      rintro _ (h | rfl)
      · exact .ax_rule (Or.inl h)
      · exact .nec_rule rfl (.ax_rule (Or.inr rfl))
    · intro hp
      exact (Nat.lt_irrefl n) ((depth _ (Nat.le_refl n) n).mp
        (sound (V := fun _ _ => False) (fun _ => validBound (n := n)) (fun _ _ hf _ v _ => hf v) hp n))
    · intro hp
      exact (Nat.lt_irrefl n) ((depth _ (Nat.le_refl n) n).mp
        (sound (V := fun _ _ => False) (fun _ => frameGL (n := n)) (fun _ _ hf _ v _ => hf v) hp n))
