import OMAStatements.S_mo_106436
import Mathlib

namespace OMA.P106436

open OMA.S_mo_106436

private def HasAbelianTrivialPi (M : CrossedModule) : Prop :=
  (∀ a b : Pi1 M, a * b = b * a) ∧ (∀ f : Pi2 M, ∀ g : M.G, M.act f.1 g = f.1)

private lemma pi1_comm_of_commGroup (M : CrossedModule) (hcomm : ∀ g₁ g₂ : M.G, g₁ * g₂ = g₂ * g₁)
    (a b : Pi1 M) : a * b = b * a := by
  rcases QuotientGroup.mk_surjective a with ⟨g₁, rfl⟩
  rcases QuotientGroup.mk_surjective b with ⟨g₂, rfl⟩
  change QuotientGroup.mk (g₁ * g₂) = QuotientGroup.mk (g₂ * g₁)
  rw [hcomm]

private lemma hasAbelianTrivialPi_of_isQuasiAbelian {M : CrossedModule} (hM : IsQuasiAbelian M) :
    HasAbelianTrivialPi M := by
  refine ⟨fun a b => ?_, fun f g => ?_⟩
  · rcases hM.2.2 a with ⟨a₀, rfl⟩
    rcases hM.2.2 b with ⟨b₀, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact pi1_comm_of_commGroup (center M) (fun g₁ g₂ => Subtype.ext (g₁.2.1 g₂.1)) a₀ b₀
  · rcases hM.1.2 f with ⟨f₀, hf₀⟩
    have hval : f.1 = f₀.1.1 := by
      have := congrArg Subtype.val hf₀
      exact this.symm
    rw [hval]
    exact f₀.1.2 g

private lemma pi2_central (M : CrossedModule) (f : Pi2 M) (h : M.F) :
    h⁻¹ * f.1 * h = f.1 := by
  have h1 : f.1⁻¹ * h * f.1 = h := by
    have hp := M.peiffer h f.1
    rw [f.2, M.act_one] at hp
    exact hp.symm
  have hcomm : h * f.1 = f.1 * h := by
    calc h * f.1 = f.1 * (f.1⁻¹ * h * f.1) := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = f.1 * h := by rw [h1]
  rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma hasAbelianTrivialPi_iff_of_quasiIso {M₁ M₂ : CrossedModule}
    (φ : CrossedModuleHom M₁ M₂) (hφ : φ.IsQuasiIso) :
    HasAbelianTrivialPi M₁ ↔ HasAbelianTrivialPi M₂ := by
  constructor
  · rintro ⟨hcomm₁, hact₁⟩
    refine ⟨fun a b => ?_, fun f₂ g₂ => ?_⟩
    · rcases hφ.2.2 a with ⟨a₁, rfl⟩
      rcases hφ.2.2 b with ⟨b₁, rfl⟩
      rw [← map_mul, ← map_mul, hcomm₁ a₁ b₁]
    · rcases hφ.1.2 f₂ with ⟨f₁, hf₁⟩
      have hfval : φ.toFunF f₁.1 = f₂.1 := congrArg Subtype.val hf₁
      rcases hφ.2.2 (QuotientGroup.mk g₂) with ⟨q₁, hq₁⟩
      rcases QuotientGroup.mk_surjective q₁ with ⟨g₁, rfl⟩
      have hqeq : (QuotientGroup.mk (φ.toFunG g₁) : Pi1 M₂) = QuotientGroup.mk g₂ := hq₁
      rw [QuotientGroup.eq] at hqeq
      rcases hqeq with ⟨h₂, hh₂⟩
      have hg₂ : g₂ = φ.toFunG g₁ * M₂.boundary h₂ := by
        calc g₂ = φ.toFunG g₁ * ((φ.toFunG g₁)⁻¹ * g₂) := by
              rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = φ.toFunG g₁ * M₂.boundary h₂ := by rw [← hh₂]
      rw [hg₂, M₂.act_mul, ← hfval, ← φ.map_act, hact₁ f₁ g₁, hfval, M₂.peiffer]
      exact pi2_central M₂ f₂ h₂
  · rintro ⟨hcomm₂, hact₂⟩
    refine ⟨fun a b => ?_, fun f₁ g₁ => ?_⟩
    · apply hφ.2.1
      rw [map_mul, map_mul, hcomm₂]
    · have hker : M₁.act f₁.1 g₁ ∈ M₁.boundary.ker := by
        rw [MonoidHom.mem_ker, M₁.equivariant, f₁.2, mul_one, inv_mul_cancel]
      have heq : φ.inducedPi2 ⟨M₁.act f₁.1 g₁, hker⟩ = φ.inducedPi2 f₁ := by
        apply Subtype.ext
        change φ.toFunF (M₁.act f₁.1 g₁) = φ.toFunF f₁.1
        rw [φ.map_act]
        exact hact₂ (φ.inducedPi2 f₁) (φ.toFunG g₁)
      exact congrArg Subtype.val (hφ.1.1 heq)

private lemma part1 (M M₀ : CrossedModule) (heq : QuasiIsoEquiv M M₀) (h₀ : IsQuasiAbelian M₀) :
    HasAbelianTrivialPi M := by
  have hiff : ∀ A B, QuasiIsoEquiv A B → (HasAbelianTrivialPi A ↔ HasAbelianTrivialPi B) := by
    intro A B h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨φ, hφ⟩
      exact hasAbelianTrivialPi_iff_of_quasiIso φ hφ
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hiff M M₀ heq).mpr (hasAbelianTrivialPi_of_isQuasiAbelian h₀)

private lemma pi_equiv_of_quasiIsoEquiv {M₁ M₂ : CrossedModule} (heq : QuasiIsoEquiv M₁ M₂) :
    Nonempty (Pi2 M₁ ≃* Pi2 M₂) ∧ Nonempty (Pi1 M₁ ≃* Pi1 M₂) := by
  induction heq with
  | rel x y hxy =>
    rcases hxy with ⟨φ, hφ⟩
    exact ⟨⟨MulEquiv.ofBijective φ.inducedPi2 hφ.1⟩, ⟨MulEquiv.ofBijective φ.inducedPi1 hφ.2⟩⟩
  | refl _ => exact ⟨⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨⟨e₂⟩, ⟨e₁⟩⟩
    exact ⟨⟨e₂.symm⟩, ⟨e₁.symm⟩⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨⟨e₂a⟩, ⟨e₁a⟩⟩
    rcases ih₂ with ⟨⟨e₂b⟩, ⟨e₁b⟩⟩
    exact ⟨⟨e₂a.trans e₂b⟩, ⟨e₁a.trans e₁b⟩⟩

private def twoTermComplex {A B : Type} [AddCommGroup A] [AddCommGroup B] (d : A →+ B) :
    AbComplex where
  X := fun n =>
    match n with
    | Int.negSucc 0 => A
    | Int.ofNat 0 => B
    | _ => PUnit
  addCommGrp := fun n =>
    match n with
    | Int.negSucc 0 => (inferInstance : AddCommGroup A)
    | Int.ofNat 0 => (inferInstance : AddCommGroup B)
    | Int.ofNat (_ + 1) => (inferInstance : AddCommGroup PUnit)
    | Int.negSucc (_ + 1) => (inferInstance : AddCommGroup PUnit)
  d := fun n =>
    match n with
    | Int.negSucc 0 => d
    | Int.ofNat 0 => 0
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc (_ + 1) => 0
  d_comp_d := fun n x => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero =>
          change d 0 = 0
          exact map_zero d
        | succ k => rfl

private lemma centerComplex_eq_twoTerm (M : CrossedModule) :
    centerComplex M = twoTermComplex (MonoidHom.toAdditive (centerBoundary M)) := rfl

private noncomputable def quotientDivisible {E : Type} [AddCommGroup E] [DivisibleBy E ℤ]
    (S : AddSubgroup E) : DivisibleBy (E ⧸ S) ℤ where
  div x n := QuotientAddGroup.mk (DivisibleBy.div (Quotient.out x) n)
  div_zero x := by
    change QuotientAddGroup.mk (DivisibleBy.div (Quotient.out x) (0 : ℤ)) = 0
    rw [DivisibleBy.div_zero]
    rfl
  div_cancel {n} x hn := by
    change n • QuotientAddGroup.mk (DivisibleBy.div (Quotient.out x) n) = x
    rw [← QuotientAddGroup.mk_zsmul, DivisibleBy.div_cancel _ hn]
    exact Quotient.out_eq x

private def twoTermHom {A₁ B₁ A₂ B₂ : Type}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
    {d₁ : A₁ →+ B₁} {d₂ : A₂ →+ B₂}
    (g₀ : A₁ →+ A₂) (g₁ : B₁ →+ B₂) (hcomm : ∀ a : A₁, d₂ (g₀ a) = g₁ (d₁ a)) :
    AbComplexHom (twoTermComplex d₁) (twoTermComplex d₂) where
  f := fun n =>
    match n with
    | Int.negSucc 0 => g₀
    | Int.ofNat 0 => g₁
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc (_ + 1) => 0
  comm := fun n x => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => rfl
    | negSucc k =>
      cases k with
      | zero => exact hcomm x
      | succ k =>
        cases k with
        | zero =>
          change (0 : A₂) = g₀ (0 : A₁)
          exact (map_zero g₀).symm
        | succ k => rfl

private lemma build_inj_quasiIso
    {K Q E D : Type}
    [AddCommGroup K] [AddCommGroup Q] [AddCommGroup E] [AddCommGroup D]
    [DivisibleBy E ℤ] [DivisibleBy D ℤ]
    (j : K →+ E) (hj : Function.Injective j)
    (q : E →+ D) (hq_surj : Function.Surjective q) (hq_ker : q.ker = j.range)
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (d : A →+ B) (eK : d.ker ≃+ K) (eQ : (B ⧸ d.range) ≃+ Q) :
    ∃ φ : AbComplexHom (twoTermComplex d) (twoTermComplex (q.prod (0 : E →+ Q))),
      φ.IsQuasiIso := by
  have hbaerE : Module.Baer ℤ E := Module.Baer.of_divisible E
  have hbaerD : Module.Baer ℤ D := Module.Baer.of_divisible D
  obtain ⟨g₀, hg₀⟩ := hbaerE.extension_property_addMonoidHom
    d.ker.subtype Subtype.val_injective (j.comp eK.toAddMonoidHom)
  have hg₀_spec : ∀ x : d.ker, g₀ x.1 = j (eK x) := fun x =>
    DFunLike.congr_fun hg₀ x
  have hwell : ∀ a₁ a₂ : A, d a₁ = d a₂ → q (g₀ a₁) = q (g₀ a₂) := by
    intro a₁ a₂ hda
    have hdiff : a₁ - a₂ ∈ d.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hda, sub_self]
    have hmem : g₀ (a₁ - a₂) ∈ q.ker := by
      rw [hq_ker]
      exact ⟨eK ⟨a₁ - a₂, hdiff⟩, (hg₀_spec ⟨a₁ - a₂, hdiff⟩).symm⟩
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hmem
    exact hmem
  let fImg : d.range →+ D :=
    { toFun := fun y => q (g₀ (Classical.choose y.2))
      map_zero' := by
        have h0 : d (Classical.choose (0 : d.range).2) = d 0 := by
          rw [Classical.choose_spec (0 : d.range).2, map_zero]
          rfl
        rw [hwell _ _ h0, map_zero, map_zero]
      map_add' := fun y₁ y₂ => by
        have hsum : d (Classical.choose (y₁ + y₂).2) =
            d (Classical.choose y₁.2 + Classical.choose y₂.2) := by
          rw [Classical.choose_spec (y₁ + y₂).2, map_add,
            Classical.choose_spec y₁.2, Classical.choose_spec y₂.2]
          rfl
        rw [hwell _ _ hsum, map_add, map_add] }
  have hfImg_apply : ∀ a : A, fImg ⟨d a, ⟨a, rfl⟩⟩ = q (g₀ a) := by
    intro a
    exact hwell _ a (Classical.choose_spec (⟨a, rfl⟩ : d a ∈ d.range))
  obtain ⟨g₁, hg₁⟩ := hbaerD.extension_property_addMonoidHom
    d.range.subtype Subtype.val_injective fImg
  have hg₁_spec : ∀ a : A, g₁ (d a) = q (g₀ a) := by
    intro a
    have := DFunLike.congr_fun hg₁ ⟨d a, ⟨a, rfl⟩⟩
    simpa [hfImg_apply a] using this
  let dInj : E →+ D × Q := q.prod (0 : E →+ Q)
  let h₁ : B →+ D × Q := g₁.prod (eQ.toAddMonoidHom.comp (QuotientAddGroup.mk' d.range))
  have hcomm : ∀ a : A, dInj (g₀ a) = h₁ (d a) := by
    intro a
    apply Prod.ext
    · exact (hg₁_spec a).symm
    · change (0 : Q) = eQ (QuotientAddGroup.mk' d.range (d a))
      have hq0 : QuotientAddGroup.mk' d.range (d a) = 0 :=
        (QuotientAddGroup.eq_zero_iff (d a)).mpr ⟨a, rfl⟩
      rw [hq0, map_zero]
  let φ := twoTermHom g₀ h₁ hcomm
  refine ⟨φ, fun n => ?_⟩
  cases n with
  | ofNat k =>
    have hsub₁ : Subsingleton ((twoTermComplex d).cohomology (Int.ofNat k)) := by
      refine ⟨fun a b => ?_⟩
      rcases QuotientAddGroup.mk_surjective a with ⟨⟨x, _⟩, rfl⟩
      rcases QuotientAddGroup.mk_surjective b with ⟨⟨y, _⟩, rfl⟩
      have hx : x = y := PUnit.ext (x : PUnit) (y : PUnit)
      exact congrArg QuotientAddGroup.mk (Subtype.ext hx)
    have hsub₂ : Subsingleton ((twoTermComplex dInj).cohomology (Int.ofNat k)) := by
      refine ⟨fun a b => ?_⟩
      rcases QuotientAddGroup.mk_surjective a with ⟨⟨x, _⟩, rfl⟩
      rcases QuotientAddGroup.mk_surjective b with ⟨⟨y, _⟩, rfl⟩
      have hx : x = y := PUnit.ext (x : PUnit) (y : PUnit)
      exact congrArg QuotientAddGroup.mk (Subtype.ext hx)
    exact ⟨fun _ _ _ => @Subsingleton.elim _ hsub₁ _ _,
      fun y => ⟨0, @Subsingleton.elim _ hsub₂ _ y⟩⟩
  | negSucc k =>
    cases k with
    | zero =>
      -- n = -1, n + 1 = 0: cohomology is coker d -> coker dInj
      constructor
      · intro x₁ x₂ hx
        rcases QuotientAddGroup.mk_surjective x₁ with ⟨⟨b₁, hb₁⟩, rfl⟩
        rcases QuotientAddGroup.mk_surjective x₂ with ⟨⟨b₂, hb₂⟩, rfl⟩
        let b₁' : B := b₁
        let b₂' : B := b₂
        have hx' : QuotientAddGroup.mk
            (s := ((twoTermComplex dInj).d (Int.negSucc 0)).range.comap
              ((twoTermComplex dInj).d 0).ker.subtype)
            (⟨h₁ b₁', by change (0 : PUnit) = 0; rfl⟩ : ((twoTermComplex dInj).d 0).ker) =
          QuotientAddGroup.mk
            (s := ((twoTermComplex dInj).d (Int.negSucc 0)).range.comap
              ((twoTermComplex dInj).d 0).ker.subtype)
            (⟨h₁ b₂', by change (0 : PUnit) = 0; rfl⟩ : ((twoTermComplex dInj).d 0).ker) := hx
        rw [QuotientAddGroup.eq] at hx'
        rcases hx' with ⟨e, he⟩
        have hpair : dInj e = -(h₁ b₁') + h₁ b₂' := he
        have hsnd : (0 : Q) = eQ (QuotientAddGroup.mk' d.range (-b₁' + b₂')) := by
          have h2 : (0 : Q) =
              -(eQ (QuotientAddGroup.mk' d.range b₁')) + eQ (QuotientAddGroup.mk' d.range b₂') :=
            congrArg Prod.snd hpair
          rw [h2, map_add, map_neg, map_add, map_neg]
        have hq0 : QuotientAddGroup.mk' d.range (-b₁' + b₂') = 0 :=
          eQ.injective (by rw [map_zero]; exact hsnd.symm)
        have hmem : -b₁' + b₂' ∈ d.range := (QuotientAddGroup.eq_zero_iff _).mp hq0
        rw [QuotientAddGroup.eq]
        rcases hmem with ⟨a, ha⟩
        exact ⟨a, ha⟩
      · intro y
        rcases QuotientAddGroup.mk_surjective y with ⟨⟨⟨d', q'⟩, _⟩, rfl⟩
        rcases QuotientAddGroup.mk_surjective (eQ.symm q') with ⟨b, hb⟩
        have hqb : eQ (QuotientAddGroup.mk' d.range b) = q' := by
          have hb' : QuotientAddGroup.mk' d.range b = eQ.symm q' := hb
          rw [hb', eQ.apply_symm_apply]
        rcases hq_surj (d' - g₁ b) with ⟨e, he⟩
        refine ⟨QuotientAddGroup.mk (⟨b, by change (0 : PUnit) = 0; rfl⟩ :
          ((twoTermComplex d).d 0).ker), ?_⟩
        change QuotientAddGroup.mk
            (s := ((twoTermComplex dInj).d (Int.negSucc 0)).range.comap
              ((twoTermComplex dInj).d 0).ker.subtype)
            (⟨h₁ b, by change (0 : PUnit) = 0; rfl⟩ : ((twoTermComplex dInj).d 0).ker) =
          QuotientAddGroup.mk
            (s := ((twoTermComplex dInj).d (Int.negSucc 0)).range.comap
              ((twoTermComplex dInj).d 0).ker.subtype)
            (⟨(d', q'), by change (0 : PUnit) = 0; rfl⟩ : ((twoTermComplex dInj).d 0).ker)
        rw [QuotientAddGroup.eq]
        refine ⟨e, ?_⟩
        change dInj e = -(h₁ b) + (d', q')
        apply Prod.ext
        · change q e = -g₁ b + d'
          rw [he, sub_eq_add_neg, add_comm]
        · change (0 : Q) = -(eQ (QuotientAddGroup.mk' d.range b)) + q'
          rw [hqb, neg_add_cancel]
    | succ k =>
      cases k with
      | zero =>
        -- n = -2, n + 1 = -1: cohomology is ker d -> ker dInj
        constructor
        · intro x₁ x₂ hx
          rcases QuotientAddGroup.mk_surjective x₁ with ⟨⟨a₁, ha₁⟩, rfl⟩
          rcases QuotientAddGroup.mk_surjective x₂ with ⟨⟨a₂, ha₂⟩, rfl⟩
          let a₁v : A := a₁
          let a₂v : A := a₂
          have ha₁v : d a₁v = 0 := ha₁
          have ha₂v : d a₂v = 0 := ha₂
          have hx' : QuotientAddGroup.mk
              (s := ((twoTermComplex dInj).d (Int.negSucc 1)).range.comap
                ((twoTermComplex dInj).d (Int.negSucc 0)).ker.subtype)
              (⟨g₀ a₁v, by
                change dInj (g₀ a₁v) = 0
                rw [hcomm, ha₁v, map_zero]⟩ : ((twoTermComplex dInj).d (Int.negSucc 0)).ker) =
            QuotientAddGroup.mk
              (s := ((twoTermComplex dInj).d (Int.negSucc 1)).range.comap
                ((twoTermComplex dInj).d (Int.negSucc 0)).ker.subtype)
              (⟨g₀ a₂v, by
                change dInj (g₀ a₂v) = 0
                rw [hcomm, ha₂v, map_zero]⟩ : ((twoTermComplex dInj).d (Int.negSucc 0)).ker) := hx
          rw [QuotientAddGroup.eq] at hx'
          rcases hx' with ⟨u, hu⟩
          have h0 : (0 : E) = -g₀ a₁v + g₀ a₂v := hu
          let a₁' : d.ker := ⟨a₁v, ha₁v⟩
          let a₂' : d.ker := ⟨a₂v, ha₂v⟩
          have hjeq : j (eK a₁') = j (eK a₂') := by
            rw [← hg₀_spec a₁', ← hg₀_spec a₂']
            exact eq_of_neg_add_eq_zero h0.symm
          have haeq : a₁' = a₂' := eK.injective (hj hjeq)
          have hval : a₁ = a₂ := congrArg Subtype.val haeq
          exact congrArg QuotientAddGroup.mk (Subtype.ext hval)
        · intro y
          rcases QuotientAddGroup.mk_surjective y with ⟨⟨e, he⟩, rfl⟩
          let e' : E := e
          have he' : dInj e' = 0 := he
          have hqe : e' ∈ q.ker := by
            rw [AddMonoidHom.mem_ker]
            exact congrArg Prod.fst he'
          rw [hq_ker] at hqe
          rcases hqe with ⟨k, hk⟩
          let a : d.ker := eK.symm k
          refine ⟨QuotientAddGroup.mk (⟨a.1, a.2⟩ : ((twoTermComplex d).d (Int.negSucc 0)).ker), ?_⟩
          change QuotientAddGroup.mk
              (s := ((twoTermComplex dInj).d (Int.negSucc 1)).range.comap
                ((twoTermComplex dInj).d (Int.negSucc 0)).ker.subtype)
              (⟨g₀ a.1, _⟩ : ((twoTermComplex dInj).d (Int.negSucc 0)).ker) =
            QuotientAddGroup.mk (⟨e', he'⟩ : ((twoTermComplex dInj).d (Int.negSucc 0)).ker)
          congr 1
          apply Subtype.ext
          change g₀ a.1 = e'
          rw [hg₀_spec a]
          change j (eK (eK.symm k)) = e'
          rw [eK.apply_symm_apply, hk]
      | succ k =>
        have hsub₁ : Subsingleton ((twoTermComplex d).cohomology (Int.negSucc (k + 2))) := by
          refine ⟨fun a b => ?_⟩
          rcases QuotientAddGroup.mk_surjective a with ⟨⟨x, _⟩, rfl⟩
          rcases QuotientAddGroup.mk_surjective b with ⟨⟨y, _⟩, rfl⟩
          have hx : x = y := PUnit.ext (x : PUnit) (y : PUnit)
          exact congrArg QuotientAddGroup.mk (Subtype.ext hx)
        have hsub₂ : Subsingleton ((twoTermComplex dInj).cohomology (Int.negSucc (k + 2))) := by
          refine ⟨fun a b => ?_⟩
          rcases QuotientAddGroup.mk_surjective a with ⟨⟨x, _⟩, rfl⟩
          rcases QuotientAddGroup.mk_surjective b with ⟨⟨y, _⟩, rfl⟩
          have hx : x = y := PUnit.ext (x : PUnit) (y : PUnit)
          exact congrArg QuotientAddGroup.mk (Subtype.ext hx)
        exact ⟨fun _ _ _ => @Subsingleton.elim _ hsub₁ _ _,
          fun y => ⟨0, @Subsingleton.elim _ hsub₂ _ y⟩⟩

private lemma twoTerm_quasiIsoEquiv {A₁ B₁ A₂ B₂ : Type}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
    (d₁ : A₁ →+ B₁) (d₂ : A₂ →+ B₂)
    (eK : d₁.ker ≃+ d₂.ker) (eQ : (B₁ ⧸ d₁.range) ≃+ (B₂ ⧸ d₂.range)) :
    AbComplexQuasiIsoEquiv (twoTermComplex d₁) (twoTermComplex d₂) := by
  let K := d₁.ker
  let Q := B₁ ⧸ d₁.range
  let E := CharacterModule K → AddCircle (1 : ℚ)
  let j : K →+ E :=
    { toFun := fun k χ => χ k
      map_zero' := funext fun χ => map_zero χ
      map_add' := fun a b => funext fun χ => map_add χ a b }
  have hj : Function.Injective j :=
    (injective_iff_map_eq_zero j).mpr fun k hk =>
      CharacterModule.eq_zero_of_character_apply (fun χ => congrFun hk χ)
  let D := E ⧸ j.range
  letI : DivisibleBy D ℤ := quotientDivisible j.range
  let q : E →+ D := QuotientAddGroup.mk' j.range
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk_surjective
  have hq_ker : q.ker = j.range := QuotientAddGroup.ker_mk' j.range
  obtain ⟨φ₁, hφ₁⟩ :=
    build_inj_quasiIso j hj q hq_surj hq_ker d₁ (AddEquiv.refl K) (AddEquiv.refl Q)
  obtain ⟨φ₂, hφ₂⟩ :=
    build_inj_quasiIso j hj q hq_surj hq_ker d₂ eK.symm eQ.symm
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨φ₁, hφ₁⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ₂, hφ₂⟩))

private def kerToAdditiveEquiv {G₁ G₂ : Type} [CommGroup G₁] [CommGroup G₂] (f : G₁ →* G₂) :
    Additive f.ker ≃+ (MonoidHom.toAdditive f).ker where
  toFun x := ⟨Additive.ofMul (Additive.toMul x).1, (Additive.toMul x).2⟩
  invFun y := Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def cokerToAdditiveEquiv {G₁ G₂ : Type} [CommGroup G₁] [CommGroup G₂]
    (f : G₁ →* G₂) :
    Additive (G₂ ⧸ f.range) ≃+ (Additive G₂ ⧸ (MonoidHom.toAdditive f).range) :=
  let qMap : G₂ →* Multiplicative (Additive G₂ ⧸ (MonoidHom.toAdditive f).range) :=
    { toFun := fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul g))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let qLift : (G₂ ⧸ f.range) →* Multiplicative (Additive G₂ ⧸ (MonoidHom.toAdditive f).range) :=
    QuotientGroup.lift f.range qMap (by
      rintro g ⟨a, rfl⟩
      change Multiplicative.ofAdd
        (QuotientAddGroup.mk (s := (MonoidHom.toAdditive f).range) (Additive.ofMul (f a))) =
        Multiplicative.ofAdd 0
      congr 1
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul a, rfl⟩)
  let toHom : Additive (G₂ ⧸ f.range) →+ (Additive G₂ ⧸ (MonoidHom.toAdditive f).range) :=
    { toFun := fun x => Multiplicative.toAdd (qLift (Additive.toMul x))
      map_zero' := rfl
      map_add' := fun x y => by
        change Multiplicative.toAdd (qLift (Additive.toMul x * Additive.toMul y)) = _
        rw [map_mul]
        rfl }
  AddEquiv.ofBijective toHom (by
      constructor
      · intro x y hxy
        rcases QuotientGroup.mk_surjective (Additive.toMul x) with ⟨g₁, hg₁⟩
        rcases QuotientGroup.mk_surjective (Additive.toMul y) with ⟨g₂, hg₂⟩
        have hx : x = Additive.ofMul (QuotientGroup.mk g₁) := congrArg Additive.ofMul hg₁.symm
        have hy : y = Additive.ofMul (QuotientGroup.mk g₂) := congrArg Additive.ofMul hg₂.symm
        rw [hx, hy] at hxy ⊢
        have hxy' : (QuotientAddGroup.mk (Additive.ofMul g₁) :
            Additive G₂ ⧸ (MonoidHom.toAdditive f).range) =
            QuotientAddGroup.mk (Additive.ofMul g₂) := hxy
        rw [QuotientAddGroup.eq] at hxy'
        rcases hxy' with ⟨a, ha⟩
        have hq : (QuotientGroup.mk g₁ : G₂ ⧸ f.range) = QuotientGroup.mk g₂ := by
          rw [QuotientGroup.eq]
          exact ⟨Additive.toMul a, ha⟩
        exact congrArg Additive.ofMul hq
      · intro z
        rcases QuotientAddGroup.mk_surjective z with ⟨g, rfl⟩
        exact ⟨Additive.ofMul (QuotientGroup.mk (Additive.toMul g)), rfl⟩)

private lemma part2 (M₁ M₂ : CrossedModule)
    (h₁ : IsQuasiAbelian M₁) (h₂ : IsQuasiAbelian M₂) (heq : QuasiIsoEquiv M₁ M₂) :
    AbComplexQuasiIsoEquiv (centerComplex M₁) (centerComplex M₂) := by
  rcases pi_equiv_of_quasiIsoEquiv heq with ⟨⟨e₂⟩, ⟨e₁⟩⟩
  let c₂₁ : Pi2 (center M₁) ≃* Pi2 M₁ := MulEquiv.ofBijective (centerIncl M₁).inducedPi2 h₁.1
  let c₂₂ : Pi2 (center M₂) ≃* Pi2 M₂ := MulEquiv.ofBijective (centerIncl M₂).inducedPi2 h₂.1
  let c₁₁ : Pi1 (center M₁) ≃* Pi1 M₁ := MulEquiv.ofBijective (centerIncl M₁).inducedPi1 h₁.2
  let c₁₂ : Pi1 (center M₂) ≃* Pi1 M₂ := MulEquiv.ofBijective (centerIncl M₂).inducedPi1 h₂.2
  let mK : (centerBoundary M₁).ker ≃* (centerBoundary M₂).ker := (c₂₁.trans e₂).trans c₂₂.symm
  let mQ : (centerG M₁ ⧸ (centerBoundary M₁).range) ≃*
      (centerG M₂ ⧸ (centerBoundary M₂).range) := (c₁₁.trans e₁).trans c₁₂.symm
  let eK : (MonoidHom.toAdditive (centerBoundary M₁)).ker ≃+
      (MonoidHom.toAdditive (centerBoundary M₂)).ker :=
    (kerToAdditiveEquiv (centerBoundary M₁)).symm.trans
      ((MulEquiv.toAdditive mK).trans (kerToAdditiveEquiv (centerBoundary M₂)))
  let eQ : (Additive (centerG M₁) ⧸ (MonoidHom.toAdditive (centerBoundary M₁)).range) ≃+
      (Additive (centerG M₂) ⧸ (MonoidHom.toAdditive (centerBoundary M₂)).range) :=
    (cokerToAdditiveEquiv (centerBoundary M₁)).symm.trans
      ((MulEquiv.toAdditive mQ).trans (cokerToAdditiveEquiv (centerBoundary M₂)))
  exact twoTerm_quasiIsoEquiv
    (MonoidHom.toAdditive (centerBoundary M₁))
    (MonoidHom.toAdditive (centerBoundary M₂))
    eK eQ

end OMA.P106436

open OMA.S_mo_106436 OMA.P106436 in
theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  exact ⟨part1, part2⟩
