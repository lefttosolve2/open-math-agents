import OMAStatements.S_mo_506166

-- Credit: @Oceanswave

/-!
Counterexample using a monoid subring `R ⊆ AddMonoidAlgebra (ZMod 2) (ℤ × ℤ × ℤ × ℤ)`.
Let `M ⊆ ℤ⁴` consist of tuples `(x, y, c, d)` with `c, d ≥ 0` such that:
- when `c + d = 0`: `x ≥ 0 ∧ y ≥ 0`,
- when `c + d = 1`: `y ≥ 1 ∨ x ≥ 0`,
- when `c + d ≥ 2`: arbitrary `x, y ∈ ℤ`.
Then `M` is an additive submonoid of `ℤ⁴`, so the elements supported on `M` form an
integral domain `R0` (lifted to `Type u` via `ULift`). Taking `a = X^(1,0,0,0)` and
`b = X^(0,1,0,0)`, every nonzero element of `M` lies in `(1,0,0,0) + M` or
`(0,1,0,0) + M`, so `|R ⧸ (I ⊔ J)| ≤ 2`. Meanwhile `0`, `X^(0,1,1,0)`, and
`X^(0,1,0,1)` lie in `I ⊓ J` and represent three distinct classes modulo
`I * J = (X^(1,1,0,0))`, giving `3 ≤ |(I ⊓ J) ⧸ K|`.
-/

namespace OMA.P506166

open scoped Pointwise

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev G := ℤ × ℤ × ℤ × ℤ

abbrev A := AddMonoidAlgebra (ZMod 2) G

def inM (g : G) : Prop :=
  0 ≤ g.2.2.1 ∧ 0 ≤ g.2.2.2 ∧
    (2 ≤ g.2.2.1 + g.2.2.2 ∨
     (g.2.2.1 + g.2.2.2 = 1 ∧ (1 ≤ g.2.1 ∨ 0 ≤ g.1)) ∨
     (g.2.2.1 + g.2.2.2 = 0 ∧ 0 ≤ g.1 ∧ 0 ≤ g.2.1))

lemma inM_zero : inM (0 : G) := by
  change inM (0, 0, 0, 0)
  dsimp [inM]
  omega

lemma inM_add {g₁ g₂ : G} (h₁ : inM g₁) (h₂ : inM g₂) : inM (g₁ + g₂) := by
  rcases g₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases g₂ with ⟨a₂, b₂, c₂, d₂⟩
  change inM (a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂)
  dsimp [inM] at h₁ h₂ ⊢
  omega

def uG : G := (1, 0, 0, 0)
def vG : G := (0, 1, 0, 0)
def w₁G : G := (0, 1, 1, 0)
def w₂G : G := (0, 1, 0, 1)

lemma inM_u : inM uG := by dsimp [inM, uG]; omega
lemma inM_v : inM vG := by dsimp [inM, vG]; omega
lemma inM_w₁ : inM w₁G := by dsimp [inM, w₁G]; omega
lemma inM_w₂ : inM w₂G := by dsimp [inM, w₂G]; omega

lemma inM_decomp {g : G} (hg : inM g) (hne : g ≠ 0) : inM (g - uG) ∨ inM (g - vG) := by
  rcases g with ⟨a, b, c, d⟩
  have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
    by_contra h
    have ha : a = 0 := by tauto
    have hb : b = 0 := by tauto
    have hc : c = 0 := by tauto
    have hd : d = 0 := by tauto
    subst ha hb hc hd
    exact hne rfl
  change inM (a - 1, b - 0, c - 0, d - 0) ∨ inM (a - 0, b - 1, c - 0, d - 0)
  dsimp [inM] at hg ⊢
  omega

def R0 : Subring A where
  carrier := {f : A | ∀ g ∈ f.coeff.support, inM g}
  zero_mem' := by
    intro g hg
    simp at hg
  one_mem' := by
    intro g hg
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hg
    have h0 : g = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hg)
    rw [h0]
    exact inM_zero
  add_mem' := by
    intro f h hf hh g hg
    rw [AddMonoidAlgebra.coeff_add] at hg
    rcases Finset.mem_union.mp (Finsupp.support_add hg) with hfg | hhg
    · exact hf g hfg
    · exact hh g hhg
  neg_mem' := by
    intro f hf g hg
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hg
    exact hf g hg
  mul_mem' := by
    intro f h hf hh g hg
    have hmul := AddMonoidAlgebra.support_coeff_mul_subset f h hg
    rcases Finset.mem_add.mp hmul with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    exact inM_add (hf g₁ hg₁) (hh g₂ hg₂)

universe u

noncomputable section

abbrev R := ULift.{u} R0

lemma instIsDomainR : IsDomain R.{u} :=
  MulEquiv.isDomain R0 ULift.ringEquiv.toMulEquiv

def val : R.{u} →+* A :=
  R0.subtype.comp ULift.ringEquiv.toRingHom

lemma val_injective : Function.Injective (val.{u}) :=
  Subtype.val_injective.comp ULift.down_injective

lemma val_mem (x : R.{u}) : ∀ g ∈ (val x).coeff.support, inM g :=
  x.down.2

def mkR (f : A) (hf : ∀ g ∈ f.coeff.support, inM g) : R.{u} :=
  ULift.up ⟨f, hf⟩

lemma single_mem {g : G} (hg : inM g) (c : ZMod 2) :
    ∀ k ∈ (AddMonoidAlgebra.single g c).coeff.support, inM k := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_single] at hk
  have hkg : k = g := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  rwa [hkg]

def singleR (g : G) (hg : inM g) (c : ZMod 2) : R.{u} :=
  mkR (AddMonoidAlgebra.single g c) (single_mem hg c)

@[simp]
lemma val_singleR (g : G) (hg : inM g) (c : ZMod 2) :
    val (singleR.{u} g hg c) = AddMonoidAlgebra.single g c := rfl

def aR : R.{u} := singleR uG inM_u 1
def bR : R.{u} := singleR vG inM_v 1
def x₁ : R.{u} := singleR w₁G inM_w₁ 1
def x₂ : R.{u} := singleR w₂G inM_w₂ 1

lemma aR_ne_zero : aR.{u} ≠ 0 := by
  intro h
  have := congrArg (fun x => (val x).coeff uG) h
  simp [aR] at this

lemma bR_ne_zero : bR.{u} ≠ 0 := by
  intro h
  have := congrArg (fun x => (val x).coeff vG) h
  simp [bR] at this

lemma val_x₁_w₁ : (val x₁.{u}).coeff w₁G = 1 := by simp [x₁]
lemma val_x₁_w₂ : (val x₁.{u}).coeff w₂G = 0 := by
  simp [x₁, Finsupp.single_eq_of_ne (show w₂G ≠ w₁G by decide)]
lemma val_x₂_w₁ : (val x₂.{u}).coeff w₁G = 0 := by
  simp [x₂, Finsupp.single_eq_of_ne (show w₁G ≠ w₂G by decide)]
lemma val_x₂_w₂ : (val x₂.{u}).coeff w₂G = 1 := by simp [x₂]

lemma singleR_mem_sup {g : G} (hg : inM g) (hne : g ≠ 0) (c : ZMod 2) :
    singleR.{u} g hg c ∈
      Ideal.span ({aR.{u}} : Set R.{u}) ⊔ Ideal.span ({bR.{u}} : Set R.{u}) := by
  rcases inM_decomp hg hne with hu | hv
  · apply Ideal.mem_sup_left
    rw [Ideal.mem_span_singleton]
    refine ⟨singleR (g - uG) hu c, ?_⟩
    apply val_injective
    simp [aR]
  · apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton]
    refine ⟨singleR (g - vG) hv c, ?_⟩
    apply val_injective
    simp [bR]

lemma x₁_mem_inf :
    x₁.{u} ∈ Ideal.span ({aR.{u}} : Set R.{u}) ⊓ Ideal.span ({bR.{u}} : Set R.{u}) := by
  constructor
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨singleR (-1, 1, 1, 0) (by dsimp [inM]; omega) 1, ?_⟩
    apply val_injective
    rw [x₁, val_singleR, map_mul, aR, val_singleR, val_singleR,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨singleR (0, 0, 1, 0) (by dsimp [inM]; omega) 1, ?_⟩
    apply val_injective
    rw [x₁, val_singleR, map_mul, bR, val_singleR, val_singleR,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1

lemma x₂_mem_inf :
    x₂.{u} ∈ Ideal.span ({aR.{u}} : Set R.{u}) ⊓ Ideal.span ({bR.{u}} : Set R.{u}) := by
  constructor
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨singleR (-1, 1, 0, 1) (by dsimp [inM]; omega) 1, ?_⟩
    apply val_injective
    rw [x₂, val_singleR, map_mul, aR, val_singleR, val_singleR,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨singleR (0, 0, 0, 1) (by dsimp [inM]; omega) 1, ?_⟩
    apply val_injective
    rw [x₂, val_singleR, map_mul, bR, val_singleR, val_singleR,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1

lemma mem_mul_coeff_zero {z : R.{u}}
    (hz : z ∈ Ideal.span ({aR.{u}} : Set R.{u}) * Ideal.span ({bR.{u}} : Set R.{u})) :
    (val z).coeff w₁G = 0 ∧ (val z).coeff w₂G = 0 := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hz
  rcases hz with ⟨r, rfl⟩
  have hab : val (aR.{u} * bR.{u}) = AddMonoidAlgebra.single (uG + vG) 1 := by
    simp [aR, bR]
  have hstep : ∀ w : G, (val ((aR.{u} * bR.{u}) * r)).coeff w = (val r).coeff (-(uG + vG) + w) := by
    intro w
    rw [map_mul, hab, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  constructor
  · rw [hstep]
    by_contra hne
    have hmem : -(uG + vG) + w₁G ∈ (val r).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hm := val_mem r _ hmem
    have heq : -(uG + vG) + w₁G = (-1, 0, 1, 0) := by decide
    rw [heq] at hm
    dsimp [inM] at hm
    omega
  · rw [hstep]
    by_contra hne
    have hmem : -(uG + vG) + w₂G ∈ (val r).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hm := val_mem r _ hmem
    have heq : -(uG + vG) + w₂G = (-1, 0, 0, 1) := by decide
    rw [heq] at hm
    dsimp [inM] at hm
    omega

theorem contradiction
    (hcard : let I : Ideal R.{u} := Ideal.span {aR.{u}}
             let J : Ideal R.{u} := Ideal.span {bR.{u}}
             let K : Submodule R.{u} ↥(I ⊓ J : Ideal R.{u}) :=
               Submodule.comap (I ⊓ J : Ideal R.{u}).subtype (I * J)
             Cardinal.mk (↥(I ⊓ J : Ideal R.{u}) ⧸ K) ≤ Cardinal.mk (R.{u} ⧸ (I ⊔ J))) :
    False := by
  dsimp only at hcard
  let I : Ideal R.{u} := Ideal.span {aR.{u}}
  let J : Ideal R.{u} := Ideal.span {bR.{u}}
  let K : Submodule R.{u} ↥(I ⊓ J : Ideal R.{u}) :=
    Submodule.comap (I ⊓ J : Ideal R.{u}).subtype (I * J)
  let s : ULift.{u} (Fin 2) → R.{u} ⧸ (I ⊔ J) := fun k =>
    Submodule.Quotient.mk (singleR 0 inM_zero (if k.down = 0 then 0 else 1))
  have hs : Function.Surjective s := by
    intro q
    rcases Submodule.Quotient.mk_surjective (I ⊔ J) q with ⟨x, rfl⟩
    let c : ZMod 2 := (val x).coeff 0
    let k : Fin 2 := if c = 0 then 0 else 1
    have hkc : (if k = 0 then (0 : ZMod 2) else 1) = c := by
      have hc01 : c = 0 ∨ c = 1 := match c with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases hc01 with hc | hc <;> simp [k, hc]
    refine ⟨ULift.up k, ?_⟩
    change Submodule.Quotient.mk (singleR 0 inM_zero (if k = 0 then 0 else 1)) =
      Submodule.Quotient.mk x
    rw [hkc, Submodule.Quotient.eq]
    let y : R.{u} := singleR 0 inM_zero c - x
    have hy0 : (val y).coeff 0 = 0 := by
      simp [y, c]
    have hy_eq : y = ∑ g ∈ (val y).coeff.support.attach,
        singleR g.1 (val_mem y g.1 g.2) ((val y).coeff g.1) := by
      apply val_injective
      apply AddMonoidAlgebra.ext
      rw [map_sum, AddMonoidAlgebra.coeff_sum]
      simp only [val_singleR, AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_attach (val y).coeff.support (fun g => Finsupp.single g ((val y).coeff g))]
      exact (Finsupp.sum_single (val y).coeff).symm
    change y ∈ I ⊔ J
    rw [hy_eq]
    refine Submodule.sum_mem (I ⊔ J) fun g _ => ?_
    have hg0 : g.1 ≠ 0 := by
      intro h0
      have hne : (val y).coeff g.1 ≠ 0 := Finsupp.mem_support_iff.mp g.2
      rw [h0] at hne
      exact hne hy0
    exact singleR_mem_sup (val_mem y g.1 g.2) hg0 ((val y).coeff g.1)
  let e₀ : ↥(I ⊓ J : Ideal R.{u}) := ⟨0, zero_mem _⟩
  let e₁ : ↥(I ⊓ J : Ideal R.{u}) := ⟨x₁, x₁_mem_inf⟩
  let e₂ : ↥(I ⊓ J : Ideal R.{u}) := ⟨x₂, x₂_mem_inf⟩
  let t : ULift.{u} (Fin 3) → ↥(I ⊓ J : Ideal R.{u}) ⧸ K := fun k =>
    match k.down with
    | ⟨0, _⟩ => Submodule.Quotient.mk e₀
    | ⟨1, _⟩ => Submodule.Quotient.mk e₁
    | ⟨2, _⟩ => Submodule.Quotient.mk e₂
  have ht : Function.Injective t := by
    rintro ⟨i⟩ ⟨j⟩ hij
    congr 1
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).1
      simp [e₀, e₁, val_x₁_w₁] at h0
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).2
      simp [e₀, e₂, val_x₂_w₂] at h0
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).1
      simp [e₀, e₁, val_x₁_w₁] at h0
    · rfl
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).1
      simp [e₁, e₂, val_x₁_w₁, val_x₂_w₁] at h0
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).2
      simp [e₀, e₂, val_x₂_w₂] at h0
    · dsimp [t] at hij
      rw [Submodule.Quotient.eq] at hij
      have h0 := (mem_mul_coeff_zero hij).1
      simp [e₁, e₂, val_x₁_w₁, val_x₂_w₁] at h0
    · rfl
  have hle1 : Cardinal.mk (ULift.{u} (Fin 3)) ≤ Cardinal.mk (↥(I ⊓ J : Ideal R.{u}) ⧸ K) :=
    Cardinal.mk_le_of_injective ht
  have hle2 : Cardinal.mk (R.{u} ⧸ (I ⊔ J)) ≤ Cardinal.mk (ULift.{u} (Fin 2)) :=
    Cardinal.mk_le_of_surjective hs
  have h32 : Cardinal.mk (ULift.{u} (Fin 3)) ≤ Cardinal.mk (ULift.{u} (Fin 2)) :=
    (hle1.trans hcard).trans hle2
  rw [Cardinal.mk_uLift, Cardinal.mk_uLift, Cardinal.lift_le, Cardinal.le_def] at h32
  rcases h32 with ⟨f⟩
  have hf := Fintype.card_le_of_injective f f.injective
  simp at hf

end

end OMA.P506166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  exact OMA.P506166.contradiction
    (@h OMA.P506166.R inferInstance OMA.P506166.instIsDomainR
      OMA.P506166.aR OMA.P506166.bR OMA.P506166.aR_ne_zero OMA.P506166.bR_ne_zero)
