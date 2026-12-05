import OMAStatements.S_mo_360060

namespace OMA.Disp

open OMA.S_mo_360060

universe u

abbrev K := ULift.{u} ℚ
abbrev R := TrivSqZeroExt K.{u} (K.{u} × K.{u})

example : CommRing R.{u} := inferInstance
example : Field K.{u} := inferInstance

lemma unit_or_sq (s : R.{u}) : IsUnit s ∨ s * s = 0 := by
  by_cases h : s.fst = 0
  · right
    ext <;> simp [h]
  · left
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma not_unbounded : ¬ unboundedRanks R.{u} := by
  rintro ⟨s, h⟩
  obtain ⟨M, hM⟩ := h ((0 : Ordinal.{u}) + 1 + 1)
  apply hM
  unfold stage
  simp only [Ordinal.limitRecOn_add_one, Ordinal.limitRecOn_zero]
  rcases unit_or_sq s with ⟨u, rfl⟩ | hs
  · have hsurj : Function.Surjective (fun x : M => MulOpposite.op (u : R) • x) := by
      intro y
      refine ⟨MulOpposite.op ((u⁻¹ : R.{u}ˣ) : R) • y, ?_⟩
      simp only [smul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
    simp only [Set.image_univ_of_surjective hsurj]
  · have h0 : ∀ x : M, MulOpposite.op s • MulOpposite.op s • x = 0 := by
      intro x
      rw [smul_smul, ← MulOpposite.op_mul, hs, MulOpposite.op_zero]; exact zero_smul R.{u}ᵐᵒᵖ x
    have hA : (fun x : M => MulOpposite.op s • x) '' ((fun x : M => MulOpposite.op s • x) '' Set.univ)
        = {0} := by
      rw [Set.image_image]
      simp only [h0]
      exact Set.univ_nonempty.image_const _
    rw [hA, Set.image_singleton, smul_zero]

/-- generalized divisibility predicate -/
def eE : R.{u}ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inr ((1 : K.{u}), (0 : K.{u})))
def dD : R.{u}ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inr ((0 : K.{u}), (1 : K.{u})))

def P (M : Type u) [AddCommGroup M] [Module R.{u}ᵐᵒᵖ M] : Ordinal.{u} → Set M :=
  WellFoundedLT.fix (fun α ih => {y | ∀ β (h : β < α), ∃ z ∈ ih β h, eE • z = dD • y})

lemma P_eq (M : Type u) [AddCommGroup M] [Module R.{u}ᵐᵒᵖ M] (α : Ordinal.{u}) :
    P M α = {y | ∀ β < α, ∃ z ∈ P M β, eE • z = dD • y} := by
  unfold P
  rw [WellFoundedLT.fix_eq]

lemma P_anti (M : Type u) [AddCommGroup M] [Module R.{u}ᵐᵒᵖ M] {α β : Ordinal.{u}}
    (h : β ≤ α) {y : M} (hy : y ∈ P M α) : y ∈ P M β := by
  rw [P_eq] at hy ⊢
  intro γ hγ
  exact hy γ (lt_of_lt_of_le hγ h)

lemma P_map (M N : Type u) [AddCommGroup M] [Module R.{u}ᵐᵒᵖ M]
    [AddCommGroup N] [Module R.{u}ᵐᵒᵖ N] (f : M →ₗ[R.{u}ᵐᵒᵖ] N) (α : Ordinal.{u}) :
    ∀ y, y ∈ P M α → f y ∈ P N α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro y hy
    rw [P_eq] at hy ⊢
    intro β hβ
    obtain ⟨z, hz, hzy⟩ := hy β hβ
    exact ⟨f z, ih β hβ z hz, by rw [← map_smul, hzy, map_smul]⟩

abbrev Nd (a : Ordinal.{u}) : Type u := {l : List a.ToType // l.IsChain (· < ·)}

noncomputable def rk {a : Ordinal.{u}} (v : Nd a) : Ordinal.{u} :=
  match v.1 with
  | [] => a
  | x :: _ => Ordinal.typein (α := a.ToType) (· < ·) x

def par {a : Ordinal.{u}} (v : Nd a) : Nd a := ⟨v.1.tail, v.2.tail⟩

lemma rk_lt {a : Ordinal.{u}} (w : Nd a) (hw : w.1 ≠ []) : rk w < rk (par w) := by
  obtain ⟨l, hl⟩ := w
  match l, hl, hw with
  | x :: [], _, _ =>
    simp only [rk, par, List.tail_cons]
    exact Ordinal.typein_lt_self x
  | x :: y :: l', hl, _ =>
    simp only [rk, par, List.tail_cons]
    rw [Ordinal.typein_lt_typein]
    exact (List.isChain_cons_cons.mp hl).1

noncomputable def E (a : Ordinal.{u}) : (Nd a →₀ K.{u}) →ₗ[K.{u}] (Nd a →₀ K.{u}) :=
  Finsupp.linearCombination K.{u} (fun w => if w.1 = [] then 0 else Finsupp.single (par w) 1)

lemma E_single {a : Ordinal.{u}} (w : Nd a) (hw : w.1 ≠ []) :
    E a (Finsupp.single w 1) = Finsupp.single (par w) 1 := by
  simp [E, hw]

lemma E_supp {a : Ordinal.{u}} (t : Nd a →₀ K.{u}) (v : Nd a) (h : E a t v ≠ 0) :
    ∃ w, t w ≠ 0 ∧ w.1 ≠ [] ∧ par w = v := by
  rw [E, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum] at h
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, Finsupp.mem_support_iff.mp hw, ?_⟩
  by_cases h0 : w.1 = []
  · simp [h0] at hne
  · refine ⟨h0, ?_⟩
    by_contra hp
    simp [h0, Finsupp.single_apply, hp] at hne

abbrev X (a : Ordinal.{u}) : Type u := (Nd a →₀ K.{u}) × (Nd a →₀ K.{u})

noncomputable def opA (a : Ordinal.{u}) : Module.End K.{u} (X a) :=
  (LinearMap.inr K.{u} _ _) ∘ₗ E a ∘ₗ (LinearMap.fst K.{u} _ _)

noncomputable def opB (a : Ordinal.{u}) : Module.End K.{u} (X a) :=
  (LinearMap.inr K.{u} _ _) ∘ₗ (LinearMap.fst K.{u} _ _)

@[simp] lemma opA_apply (a : Ordinal.{u}) (x : X a) : opA a x = (0, E a x.1) := rfl
@[simp] lemma opB_apply (a : Ordinal.{u}) (x : X a) : opB a x = (0, x.1) := rfl

noncomputable def phiF (a : Ordinal.{u}) (s : R.{u}) : Module.End K.{u} (X a) :=
  s.fst • LinearMap.id + s.snd.1 • opA a + s.snd.2 • opB a

lemma phiF_apply (a : Ordinal.{u}) (s : R.{u}) (x : X a) :
    phiF a s x = (s.fst • x.1, s.fst • x.2 + s.snd.1 • E a x.1 + s.snd.2 • x.1) := by
  refine Prod.ext ?_ ?_ <;> simp [phiF]

noncomputable def phi (a : Ordinal.{u}) : R.{u}ᵐᵒᵖ →+* Module.End K.{u} (X a) where
  toFun s := phiF a s.unop
  map_one' := by
    apply LinearMap.ext; intro x
    rw [phiF_apply]
    refine Prod.ext ?_ ?_ <;> simp
  map_mul' s t := by
    apply LinearMap.ext; intro x
    change phiF a (s*t).unop x = phiF a s.unop (phiF a t.unop x)
    rw [MulOpposite.unop_mul, phiF_apply, phiF_apply, phiF_apply]
    refine Prod.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, mul_smul]
      rw [smul_comm]
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, map_add, map_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, smul_eq_mul, add_smul, mul_smul, smul_add]
      module
  map_zero' := by
    apply LinearMap.ext; intro x
    change phiF a 0 x = 0
    rw [phiF_apply]
    refine Prod.ext ?_ ?_ <;> simp
  map_add' s t := by
    apply LinearMap.ext; intro x
    change phiF a (s + t).unop x = phiF a s.unop x + phiF a t.unop x
    rw [MulOpposite.unop_add, phiF_apply, phiF_apply, phiF_apply]
    refine Prod.ext ?_ ?_ <;> simp [add_smul] <;> abel

def Mo (a : Ordinal.{u}) : Type u := X a

def toMo {a : Ordinal.{u}} (x : X a) : Mo a := x
def ofMo {a : Ordinal.{u}} (x : Mo a) : X a := x

noncomputable instance (a : Ordinal.{u}) : AddCommGroup (Mo a) :=
  inferInstanceAs (AddCommGroup (X a))

noncomputable instance (a : Ordinal.{u}) : Module R.{u}ᵐᵒᵖ (Mo a) :=
  Module.compHom (X a) (phi a)

lemma eE_smul (a : Ordinal.{u}) (x : Mo a) : eE • x = toMo ((0, E a (ofMo x).1) : X a) := by
  show (phiF a (TrivSqZeroExt.inr ((1 : K.{u}), (0 : K.{u}))) (ofMo x) : X a) =
    ((0, E a (ofMo x).1) : X a)
  rw [phiF_apply]
  refine Prod.ext ?_ ?_ <;> simp

lemma dD_smul (a : Ordinal.{u}) (x : Mo a) : dD • x = toMo ((0, (ofMo x).1) : X a) := by
  show (phiF a (TrivSqZeroExt.inr ((0 : K.{u}), (1 : K.{u}))) (ofMo x) : X a) =
    ((0, (ofMo x).1) : X a)
  rw [phiF_apply]
  refine Prod.ext ?_ ?_ <;> simp

lemma upper (a : Ordinal.{u}) (α : Ordinal.{u}) :
    ∀ y : Mo a, y ∈ P (Mo a) α → ∀ v, (ofMo y).1 v ≠ 0 → α ≤ rk v := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro y hy v hv
    by_contra hlt'
    have hlt := not_le.mp hlt'
    rw [P_eq] at hy
    obtain ⟨z, hz, hzy⟩ := hy (rk v) hlt
    rw [eE_smul, dD_smul] at hzy
    have hE : E a (ofMo z).1 = (ofMo y).1 := congrArg (fun q : Mo a => (ofMo q).2) hzy
    obtain ⟨w, hw, hw0, hpw⟩ := E_supp _ v (hE ▸ hv)
    have h1 := ih (rk v) hlt z hz w hw
    have h2 := rk_lt w hw0
    rw [hpw] at h2
    exact absurd h1 (not_le.mpr h2)

lemma rk_le (a : Ordinal.{u}) (v : Nd a) : rk v ≤ a := by
  obtain ⟨l, hl⟩ := v
  match l, hl with
  | [], _ => exact le_rfl
  | x :: _, _ => exact (Ordinal.typein_lt_self x).le

lemma lower (a : Ordinal.{u}) (α : Ordinal.{u}) :
    ∀ v : Nd a, rk v = α → toMo ((Finsupp.single v 1, 0) : X a) ∈ P (Mo a) α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro v hv
    rw [P_eq]
    intro β hβ
    have hβa : β < Ordinal.type (α := a.ToType) (· < ·) := by
      rw [Ordinal.type_toType]
      exact lt_of_lt_of_le hβ (hv ▸ rk_le a v)
    set x := Ordinal.enum (α := a.ToType) (· < ·) ⟨β, hβa⟩ with hx
    have htx : Ordinal.typein (α := a.ToType) (· < ·) x = β := Ordinal.typein_enum _ hβa
    have hch : (x :: v.1).IsChain (· < ·) := by
      rw [List.isChain_cons]
      refine ⟨?_, v.2⟩
      intro y hy
      obtain ⟨l, hl⟩ := v
      match l, hl, hy with
      | y' :: l', hl, hy =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have : rk (⟨y' :: l', hl⟩ : Nd a) = Ordinal.typein (α := a.ToType) (· < ·) y' := rfl
        rw [← Ordinal.typein_lt_typein (· < ·), htx, ← this, hv]
        exact hβ
    let w : Nd a := ⟨x :: v.1, hch⟩
    have hrw : rk w = β := htx
    refine ⟨toMo ((Finsupp.single w 1, 0) : X a), ih β hβ w hrw, ?_⟩
    rw [eE_smul, dD_smul]
    have hpw : par w = v := rfl
    show toMo ((0, E a (Finsupp.single w 1)) : X a) = toMo ((0, Finsupp.single v 1) : X a)
    rw [E_single w (by simp [w]), hpw]

lemma pc : properClassOfPointedModules R.{u} := by
  intro I M x
  classical
  let ρ : I → Ordinal.{u} := fun i => sInf {α | x i ∉ P (M i) α}
  let a : Ordinal.{u} := ⨆ i, ρ i
  let root : Nd a := ⟨[], List.isChain_nil⟩
  let y : Mo a := toMo ((Finsupp.single root 1, 0) : X a)
  refine ⟨ModuleCat.of R.{u}ᵐᵒᵖ (Mo a), y, fun i hw => ?_⟩
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hw
  have hy : y ∈ P (Mo a) a := lower a a root rfl
  have hy' : y ∉ P (Mo a) (a + 1) := by
    intro h
    have := upper a (a + 1) y h root (by simp [y, ofMo, toMo])
    exact absurd this (not_le.mpr (Order.lt_add_one_iff.2 le_rfl))
  by_cases hall : ∀ α, x i ∈ P (M i) α
  · apply hy'
    have := P_map _ _ f (a + 1) (x i) (hall _)
    rw [hf] at this
    exact this
  · have hall : {α | x i ∉ P (M i) α}.Nonempty := by
      by_contra hne
      exact hall fun α => by_contra fun hα => hne ⟨α, hα⟩
    have hmem : ρ i ∈ {α | x i ∉ P (M i) α} := csInf_mem hall
    have hle : ρ i ≤ a := Ordinal.le_iSup ρ i
    apply hmem
    have := P_map _ _ g a y hy
    rw [hg] at this
    exact P_anti _ hle this

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360060.main) := by
  intro h
  exact OMA.Disp.not_unbounded ((h OMA.Disp.R).2 OMA.Disp.pc)

