import OMAStatements.S_mo_453519

namespace QuandleShift

open OMA.S_mo_453519
open Set Filter
open scoped OnePoint Topology

abbrev Q := OnePoint ℤ ⊕ Unit

def shiftInt : ℤ ≃ₜ ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := by change (n + 1) - 1 = n; omega
  right_inv n := by change (n - 1) + 1 = n; omega
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def Shift : OnePoint ℤ ≃ₜ OnePoint ℤ := shiftInt.onePointCongr

def act (x y : Q) : Q :=
  match y with
  | .inl _ => x
  | .inr _ => x.map Shift id

def inv (x y : Q) : Q :=
  match y with
  | .inl _ => x
  | .inr _ => x.map Shift.symm id

def A : QuandleOps Q where
  act := act
  inv := inv
  idem x := by cases x <;> rfl
  right_inv x y := by cases y <;> cases x <;> simp [act, inv]
  left_inv x y := by cases y <;> cases x <;> simp [act, inv]
  distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

lemma continuous_piece (h : OnePoint ℤ → OnePoint ℤ) (hc : Continuous h) :
    Continuous (fun p : Q × Q => match p.2 with
      | .inl _ => p.1
      | .inr _ => p.1.map h id) := by
  let h' : Q → Q := Sum.map h id
  have hc' : Continuous h' := continuous_sumMap.2 ⟨hc, continuous_id⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y | y⟩
  · apply continuous_fst.continuousAt.congr
    filter_upwards [continuous_snd.continuousAt (isOpen_range_inl.mem_nhds
      (mem_range_self y))] with p hp
    rcases hp with ⟨t, ht⟩
    rw [← ht]
  · have hcp : Continuous (fun p : Q × Q => h' p.1) := hc'.comp continuous_fst
    apply hcp.continuousAt.congr
    filter_upwards [continuous_snd.continuousAt (isOpen_range_inr.mem_nhds
      (mem_range_self y))] with p hp
    rcases hp with ⟨t, ht⟩
    rw [← ht]

def point (n : ℤ) : Q := .inl (n : OnePoint ℤ)
def limitPoint : Q := .inl ∞
def trigger : Q := .inr ()

lemma collapse {F : Type*} [TopologicalSpace F] [DiscreteTopology F]
    (B : QuandleOps F) (f : Q → F) (hf : Continuous f) (hh : IsHom A B f) :
    f (point 0) = f limitPoint := by
  have hstep (n : ℤ) : f (point (n+1)) = f limitPoint ↔ f (point n) = f limitPoint := by
    have hn : A.act (point n) trigger = point (n+1) := rfl
    have hi : A.act limitPoint trigger = limitPoint := rfl
    have hn' := hh.1 (point n) trigger
    have hi' := hh.1 limitPoint trigger
    rw [hn] at hn'
    rw [hi] at hi'
    constructor
    · intro h
      have he := congrArg (fun a => B.inv a (f trigger)) (hn'.symm.trans (h.trans hi'))
      simpa only [B.right_inv] using he
    · intro h
      exact hn'.trans ((congrArg (fun a => B.act a (f trigger)) h).trans hi'.symm)
  have heq (n : ℤ) : (f (point n) = f limitPoint) ↔ f (point 0) = f limitPoint := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hstep _).trans ih
    | pred n ih =>
      exact (hstep (-(n : ℤ) - 1)).symm.trans (by simpa using ih)
  have ht : Tendsto (fun n : ℤ => f (point n)) (coclosedCompact ℤ) (𝓝 (f limitPoint)) :=
    (hf.comp continuous_inl).continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
  rw [nhds_discrete] at ht
  obtain ⟨n, hn⟩ := (tendsto_pure.1 ht).exists
  exact (heq n).1 hn

universe u

def LiftA : QuandleOps (ULift.{u} Q) where
  act x y := ⟨A.act x.down y.down⟩
  inv x y := ⟨A.inv x.down y.down⟩
  idem x := congrArg ULift.up (A.idem x.down)
  right_inv x y := congrArg ULift.up (A.right_inv x.down y.down)
  left_inv x y := congrArg ULift.up (A.left_inv x.down y.down)
  distrib x y z := congrArg ULift.up (A.distrib x.down y.down z.down)

theorem counter : ¬ (type_of% @OMA.S_mo_453519.main.{u}) := by
  intro h
  let down : ULift.{u} Q ≃ₜ Q := Homeomorph.ulift
  have hStone : CompactSpace (ULift.{u} Q) ∧ T2Space (ULift.{u} Q) ∧
      TotallyDisconnectedSpace (ULift.{u} Q) :=
    ⟨inferInstance, down.symm.t2Space, down.isEmbedding.isTotallyDisconnected_range.1
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have hp := (h (ULift.{u} Q) inferInstance LiftA
    (down.symm.continuous.comp ((continuous_piece Shift Shift.continuous).comp
      ((down.continuous.comp continuous_fst).prodMk (down.continuous.comp continuous_snd))))
    (down.symm.continuous.comp ((continuous_piece Shift.symm Shift.symm.continuous).comp
      ((down.continuous.comp continuous_fst).prodMk (down.continuous.comp continuous_snd))))).1 hStone
  obtain ⟨I, _, ord, _, F, _, B, bond, _, _, _, e, he⟩ := hp
  let _ := ord
  let _ : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
  have eq : e (ULift.up (point 0)) = e (ULift.up limitPoint) := by
    apply Subtype.ext
    funext i
    let _ : DiscreteTopology (F i) := ⟨rfl⟩
    have hcont : Continuous (fun x : Q => (e (ULift.up x)).val i) := by
      exact (continuous_apply i).comp (continuous_subtype_val.comp
        (e.continuous.comp down.symm.continuous))
    exact collapse (B i) _ hcont ⟨fun x y => (he i).1 (ULift.up x) (ULift.up y),
      fun x y => (he i).2 (ULift.up x) (ULift.up y)⟩
  have heq := congrArg ULift.down (e.injective eq)
  exact OnePoint.coe_ne_infty 0 (Sum.inl.inj heq)

end QuandleShift

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453519.main) := by
  exact QuandleShift.counter
