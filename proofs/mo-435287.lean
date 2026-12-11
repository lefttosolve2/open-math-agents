import OMAStatements.S_mo_435287
import Mathlib

open OMA.S_mo_435287
open ModalFormula

namespace OMA.P_mo_435287

def cf : ArithFormula → Nat
  | .prf _ n => n + 1
  | _ => 0

def cp : List ArithFormula → Nat
  | [] => 0
  | f :: p => max (cf f) (cp p) + 1

theorem cp_gt (p : List ArithFormula) (f : ArithFormula) (hm : f ∈ p) :
    cf f < cp p := by
  induction p with
  | nil => simp at hm
  | cons a p ih =>
    simp only [List.mem_cons] at hm
    simp only [cp]
    rcases hm with rfl | hm
    · omega
    · have := ih hm
      omega

theorem sound4 {Γ : ModalFormula → Prop} {F : KripkeFrame}
    {V : Nat → F.W → Prop} (ht : F.IsTransitive)
    (hg : ∀ f, Γ f → ∀ w, forces F V w f)
    {f : ModalFormula} (hp : ProvK4With Γ f) : ∀ w, forces F V w f := by
  classical
  induction hp with
  | ax_global h => exact hg _ h
  | ax_k => intro w; simp only [forces]; tauto
  | ax_s => intro w; simp only [forces]; tauto
  | ax_efq => intro w; simp only [mNot, forces]; tauto
  | ax_dist => intro w h h' u hu; exact h u hu (h' u hu)
  | ax_four => intro w h u hu v hv; exact h v (ht w u v hu hv)
  | mp _ _ ih ih' => intro w; exact ih w (ih' w)
  | nec _ ih => intro w u _; exact ih u

theorem soundGL {Γ : ModalFormula → Prop} {F : KripkeFrame}
    {V : Nat → F.W → Prop} (ht : F.IsTransitive) (hwf : F.IsConvWellFounded)
    (hg : ∀ f, Γ f → ∀ w, forces F V w f)
    {f : ModalFormula} (hp : ProvGLWith Γ f) : ∀ w, forces F V w f := by
  classical
  induction hp with
  | ax_global h => exact hg _ h
  | ax_k => intro w; simp only [forces]; tauto
  | ax_s => intro w; simp only [forces]; tauto
  | ax_efq => intro w; simp only [mNot, forces]; tauto
  | ax_dist => intro w h h' u hu; exact h u hu (h' u hu)
  | ax_four => intro w h u hu v hv; exact h v (ht w u v hu hv)
  | ax_lob f =>
    intro w h u
    induction u using hwf.induction with
    | h u ih =>
      intro hu
      exact h u hu (fun v hv => ih v hv (ht w u v hu hv))
  | mp _ _ ih ih' => intro w; exact ih w (ih' w)
  | nec _ ih => intro w u _; exact ih u

def reflFrame : KripkeFrame := ⟨Unit, fun _ _ => True⟩
def falseVal : Nat → reflFrame.W → Prop := fun _ _ => False

theorem reflTrans : reflFrame.IsTransitive := by intro x y z _ _; trivial

theorem unguardedFalse (h c : Nat) (p : Nat)
    (hp : ProvK4With (CritchUnguardedAxioms h c) (atom p)) : False := by
  apply sound4 (V := falseVal) reflTrans _ hp ()
  intro f hf w
  rcases hf with rfl | rfl | rfl <;> simp [forces, mIff, mNot, falseVal, reflFrame]

variable {Γ : ModalFormula → Prop}

theorem liftK {a b : ModalFormula} (h : ProvK4With Γ b) :
    ProvK4With Γ (imp a b) :=
  .mp (.ax_k b a) h

theorem underK {a b c : ModalFormula} (h : ProvK4With Γ (imp a (imp b c)))
    (h' : ProvK4With Γ (imp a b)) : ProvK4With Γ (imp a c) :=
  .mp (.mp (.ax_s a b c) h) h'

theorem chainK {a b c : ModalFormula} (h : ProvK4With Γ (imp a b))
    (h' : ProvK4With Γ (imp b c)) : ProvK4With Γ (imp a c) :=
  underK (liftK h') h

theorem boxK {a b : ModalFormula} (h : ProvK4With Γ (imp a b)) :
    ProvK4With Γ (imp (box a) (box b)) :=
  .mp (.ax_dist a b) (.nec h)

theorem fixedK {q d : ModalFormula} (hd : ProvK4With Γ (imp (box d) d))
    (h : ProvK4With Γ (imp q (imp (box q) d)))
    (h' : ProvK4With Γ (imp (imp (box q) d) q)) :
    ProvK4With Γ q ∧ ProvK4With Γ d := by
  have h1 := chainK (boxK h) (ProvK4With.ax_dist (Γ := Γ) (box q) d)
  have h2 := underK h1 (ProvK4With.ax_four (Γ := Γ) q)
  have h3 := ProvK4With.mp h' (chainK h2 hd)
  exact ⟨h3, ProvK4With.mp (ProvK4With.mp h h3) (.nec h3)⟩

theorem iffK {a b : ModalFormula} (ha : ProvK4With Γ a) (hb : ProvK4With Γ b) :
    ProvK4With Γ (mIff a b) := by
  let x := imp a b
  let y := imp b a
  have hx : ProvK4With Γ x := liftK hb
  have hy : ProvK4With Γ y := liftK ha
  let z := imp x (mNot y)
  have hi : ProvK4With Γ (imp z z) :=
    underK (.ax_k z (imp z z)) (.ax_k z z)
  exact underK (underK hi (liftK hx)) (liftK hy)

end OMA.P_mo_435287

open OMA.P_mo_435287

theorem OMA.solution : type_of% @OMA.S_mo_435287.main := by
  refine ⟨⟨⟨⟨cf, cp, fun _ _ => Nat.lt_succ_self _, cp_gt⟩⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro M C p hm
    exact (Nat.lt_asymm (M.prf_gt_arg _ _)) (M.proof_gt_mem _ _ hm)
  · intro F f ht hp V _ w
    exact sound4 ht (fun _ h => False.elim h) hp w
  · intro h c
    exact ⟨unguardedFalse h c c, unguardedFalse h c h⟩
  · intro Γ C hd
    refine ⟨fun _ h h' => fixedK hd h h', ?_, ?_⟩
    · intro Q h h'
      obtain ⟨hq, hc⟩ := fixedK (boxK hd) h h'
      exact ⟨hq, hc, .mp hd hc⟩
    · intro P Q h h' g g'
      exact iffK (fixedK hd h h').1 (fixedK (boxK hd) g g').1
  · intro F f ht hwf hp V _ w
    exact soundGL ht hwf (fun _ h => False.elim h) hp w
  · intro p
    refine ⟨ProvGLWith.ax_lob _, ?_⟩
    intro hp
    have h := sound4 (V := falseVal) reflTrans (fun _ h => False.elim h) hp ()
    simpa [forces, falseVal, reflFrame] using h
  · intro Γ H C h
    have hh := ProvGLWith.mp h (ProvGLWith.mp (.ax_lob H) (.nec h))
    exact ⟨hh, fun g g' => .mp g' (.mp g hh)⟩
