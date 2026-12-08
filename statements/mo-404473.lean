import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finset.Interval
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Spectral sequences from homological and quantum filtrations on a Szabo-type complex

Formalizes MathOverflow question 404473 (https://mathoverflow.net/questions/404473):
given a bigraded `ZMod 2`-complex `C^{h, q}` equipped with differential components `d_i` of
bidegree `(i, 2i - 2)` for `1 <= i <= n` (such as Szabo's geometric Khovanov complex of an
`n`-crossing oriented link diagram in arXiv:1010.4252v2, where `d_1` is the mod-2 Khovanov
differential and `delta_Sz = sum_{i=1}^n d_i`), comparing the spectral sequence `E_r` of the
decreasing homological filtration `F^p C = {x : forall (h, q) in supp x, p <= h}` with:

1. the spectral sequence `E'_r` of the raw decreasing quantum filtration
   `F'^s C = {x : forall (h, q) in supp x, s <= q}`, and
2. the spectral sequence `E''_r` of the half-quantum filtration
   `F''^t C = {x : forall (h, q) in supp x, t <= Int.ediv q 2}` (indexing quantum degree in steps
   of `2`, since every `d_i` shifts `q` by the even integer `2i - 2`).

Because every `d_i` decreases the `delta`-grading `c = q - 2h` by `2`, on each `delta`-homogeneous
slice `c` the homological and quantum filtrations differ by the exact affine shift `q = 2h + c`.
Thus:
- For the raw quantum filtration, `E_r^{h, q} ~= E'_{2r - 2}{}^{q, h}` as differential bigraded
  `ZMod 2`-vector spaces for all `r >= 1`, and for all `r >= 2` the odd page differential
  vanishes (`d'_{2r - 3} = 0`) with `E_r^{h, q} ~= E'_{2r - 3}{}^{q, h}`.
- In particular `E_2 ~= E'_1 ~= E'_2 ~= H(C, d_1)` (the mod-2 Khovanov homology page).
- For the half-quantum filtration, `E_{i + 1} ~= E''_i` as differential bigraded
  `ZMod 2`-vector spaces for all `i >= 0` (confirming the hunch `E_{i+1} = E'_i` once quantum
  grading is counted in steps of `2`).
- For every finite-dimensional complex with nonzero `E_2`-differential `d_2 != 0` (witnessed in
  odd knot quantum parity), `finrank E_3 < finrank E'_2`, so the unhalved equality `E_{i+1} ~= E'_i`
  fails at `i = 2`.
- On bounded (finitely supported) complexes, both spectral sequences stabilize to `H(C, delta_Sz)`.
-/

namespace OMA.S_mo_404473

open scoped BigOperators DirectSum

universe u

/-- Total space `⨁_{(h, q) ∈ ℤ × ℤ} C^{h, q}` of a bigraded `ZMod 2`-vector space. -/
abbrev Tot (C : ℤ → ℤ → Type u) [∀ h q, AddCommGroup (C h q)] : Type u :=
  ⨁ p : ℤ × ℤ, C p.1 p.2

/-- Lift of a homogeneous linear map of bidegree `(i, 2i - 2)` to `Tot C`. -/
def shiftMap (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (i : ℕ)
    (f : ∀ h q : ℤ, C h q →ₗ[ZMod 2] C (h + i) (q + (2 * (i : ℤ) - 2))) :
    Tot C →ₗ[ZMod 2] Tot C :=
  DirectSum.toModule (ZMod 2) (ℤ × ℤ) (Tot C) fun p =>
    (DirectSum.lof (ZMod 2) (ℤ × ℤ) (fun a => C a.1 a.2)
      (p.1 + i, p.2 + (2 * (i : ℤ) - 2))).comp (f p.1 p.2)

/-- Total Szabo differential `δ_Sz = ∑_{i=1}^n d_i`. -/
def totDiff (n : ℕ) (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (d : (i : ℕ) → ∀ h q : ℤ, C h q →ₗ[ZMod 2] C (h + i) (q + (2 * (i : ℤ) - 2))) :
    Tot C →ₗ[ZMod 2] Tot C :=
  ∑ i ∈ Finset.Icc 1 n, shiftMap C i (d i)

/-- A family `{d_i}` of bidegree `(i, 2i - 2)` differentials supported on `1 <= i <= n` whose sum
`δ_Sz = ∑_{i=1}^n d_i` satisfies `δ_Sz^2 = 0`. -/
structure SzaboDiff (n : ℕ) (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)] where
  d : (i : ℕ) → ∀ h q : ℤ, C h q →ₗ[ZMod 2] C (h + i) (q + (2 * (i : ℤ) - 2))
  d_zero : ∀ i : ℕ, i = 0 ∨ n < i → ∀ h q : ℤ, d i h q = 0
  d_sq : (totDiff n C d).comp (totDiff n C d) = 0

/-- The first component `d_1` (the mod-2 Khovanov differential), of bidegree `(1, 0)`. -/
def khDiff (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (d : (i : ℕ) → ∀ h q : ℤ, C h q →ₗ[ZMod 2] C (h + i) (q + (2 * (i : ℤ) - 2))) :
    Tot C →ₗ[ZMod 2] Tot C :=
  shiftMap C 1 (d 1)

/-- Submodule of `Tot C` supported on coordinates satisfying predicate `P : ℤ × ℤ → Prop`. -/
def coordSub (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (P : ℤ × ℤ → Prop) : Submodule (ZMod 2) (Tot C) where
  carrier := {x | ∀ a : ℤ × ℤ, x a ≠ 0 → P a}
  add_mem' := fun {x _} hx hy a ha =>
    Or.elim (Classical.em (x a = 0))
      (fun h0 => hy a fun h1 =>
        ha ((DFinsupp.add_apply _ _ a).trans ((congrArg₂ (· + ·) h0 h1).trans (add_zero 0))))
      (hx a)
  zero_mem' := fun a ha => False.elim (ha (DFinsupp.zero_apply a))
  smul_mem' := fun c _ hx a ha =>
    hx a fun h0 => ha ((DFinsupp.smul_apply c _ a).trans
      ((congrArg (c • ·) h0).trans (smul_zero c)))

/-- Decreasing homological filtration `F^p C = {x : ∀ (h, q) ∈ supp x, p ≤ h}`. -/
def homFilt (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (p : ℤ) : Submodule (ZMod 2) (Tot C) :=
  coordSub C (fun a => p ≤ a.1)

/-- Raw decreasing quantum filtration `F'^s C = {x : ∀ (h, q) ∈ supp x, s ≤ q}`. -/
def quantFilt (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (s : ℤ) : Submodule (ZMod 2) (Tot C) :=
  coordSub C (fun a => s ≤ a.2)

/-- Half-quantum decreasing filtration `F''^t C = {x : ∀ (h, q) ∈ supp x, t ≤ Int.ediv q 2}`. -/
def halfQuantFilt (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (t : ℤ) : Submodule (ZMod 2) (Tot C) :=
  coordSub C (fun a => t ≤ Int.ediv a.2 2)

/-- The `δ`-grading homogeneous submodule `C_c = {x : ∀ (h, q) ∈ supp x, q - 2h = c}`. -/
def deltaSub (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (c : ℤ) : Submodule (ZMod 2) (Tot C) :=
  coordSub C (fun a => a.2 - 2 * a.1 = c)

/-- Standard approximate cycles `Z_r^p = {x ∈ F^p | δ x ∈ F^{p + r}}`. -/
def cycles {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (r p : ℤ) : Submodule (ZMod 2) V where
  carrier := {x | x ∈ F p ∧ δ x ∈ F (p + r)}
  add_mem' := fun hx hy => ⟨(F p).add_mem hx.1 hy.1,
    (map_add δ _ _).symm ▸ (F (p + r)).add_mem hx.2 hy.2⟩
  zero_mem' := ⟨(F p).zero_mem, (map_zero δ).symm ▸ (F (p + r)).zero_mem⟩
  smul_mem' := fun c _ hx => ⟨(F p).smul_mem c hx.1,
    (map_smul δ c _).symm ▸ (F (p + r)).smul_mem c hx.2⟩

/-- Standard approximate boundaries `B_r^p = F^p ∩ δ(F^{p - r})`. -/
def boundaries {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (r p : ℤ) : Submodule (ZMod 2) V :=
  F p ⊓ (F (p - r)).map δ

/-- The denominator `Z_{r - 1}^{p + 1} + B_{r - 1}^p` pulled back inside `Z_r^p`. -/
def denom {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (r : ℕ) (p : ℤ) :
    Submodule (ZMod 2) (cycles F δ r p) :=
  (cycles F δ ((r : ℤ) - 1) (p + 1) ⊔ boundaries F δ ((r : ℤ) - 1) p).comap
    (cycles F δ r p).subtype

/-- The `r`-th spectral sequence page component `E_r^p = Z_r^p / (Z_{r-1}^{p+1} + B_{r-1}^p)`. -/
abbrev Page {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (r : ℕ) (p : ℤ) : Type u :=
  cycles F δ r p ⧸ denom F δ r p

/-- Total `r`-th spectral sequence page `E_r = ⨁_{p ∈ ℤ} E_r^p`. -/
abbrev TotalPage {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (r : ℕ) : Type u :=
  ⨁ p : ℤ, Page F δ r p

/-- Induced differential `d_r^p : E_r^p → E_r^{p + r}` on the `r`-th page. -/
def pageDiff {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (hδ2 : δ.comp δ = 0)
    (r : ℕ) (p : ℤ) : Page F δ r p →ₗ[ZMod 2] Page F δ r (p + r) :=
  Submodule.liftQ (denom F δ r p)
    ((denom F δ r (p + r)).mkQ.comp
      (LinearMap.codRestrict (cycles F δ r (p + r))
        (δ.comp (cycles F δ r p).subtype)
        (fun x => ⟨x.2.2,
          Eq.subst (motive := fun v => v ∈ F (p + r + r))
            (LinearMap.congr_fun hδ2 x.1).symm
            (F (p + r + r)).zero_mem⟩)))
    (fun x hx =>
      Submodule.mem_comap.mpr
        ((Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_comap.mpr
            (Exists.elim (Submodule.mem_sup.mp hx) fun y hy =>
              Exists.elim hy.2 fun z hz =>
                show δ x.1 ∈ _ from
                  Eq.subst (motive := fun v => v ∈ _)
                    ((congrArg δ hz.2).symm.trans (map_add δ y z)).symm
                    (Submodule.add_mem _
                      (Submodule.mem_sup_right
                        ⟨Eq.subst (motive := fun k => δ y ∈ F k)
                            ((add_assoc p 1 ((r : ℤ) - 1)).trans
                              (congrArg (p + ·) (add_sub_cancel 1 (r : ℤ))))
                            hy.1.2,
                          ⟨y, Eq.subst (motive := fun k => y ∈ F k)
                            ((sub_sub_eq_add_sub (p + (r : ℤ)) (r : ℤ) 1).trans
                              ((congrArg (· - (r : ℤ)) (add_right_comm p (r : ℤ) 1)).trans
                                (add_sub_cancel_right (p + 1) (r : ℤ)))).symm
                            hy.1.1, rfl⟩⟩)
                      (Exists.elim hz.1.2 fun w hw =>
                        Eq.subst (motive := fun v => v ∈ _)
                          (hw.2.symm ▸ (LinearMap.congr_fun hδ2 w).symm)
                          (Submodule.zero_mem _)))))))

/-- Total differential `d_r : E_r → E_r` assembling `d_r^p : E_r^p → E_r^{p + r}`. -/
def totalPageDiff {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (hδ2 : δ.comp δ = 0)
    (r : ℕ) : TotalPage F δ r →ₗ[ZMod 2] TotalPage F δ r :=
  DirectSum.toModule (ZMod 2) ℤ (TotalPage F δ r) fun p =>
    (DirectSum.lof (ZMod 2) ℤ (Page F δ r) (p + r)).comp (pageDiff F δ hδ2 r p)

/-- Image of the `δ`-homogeneous slice `C_c` in `E_r^p`, embedded into `TotalPage F δ r`. -/
def pageSlice {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
    (F : ℤ → Submodule (ZMod 2) (Tot C)) (δ : Tot C →ₗ[ZMod 2] Tot C)
    (c : ℤ) (r : ℕ) (p : ℤ) : Submodule (ZMod 2) (TotalPage F δ r) :=
  (((deltaSub C c).comap (cycles F δ r p).subtype).map (denom F δ r p).mkQ).map
    (DirectSum.lof (ZMod 2) ℤ (Page F δ r) p)

/-- Homology `ker δ / (im δ ∩ ker δ)` of a linear endomorphism `δ`. -/
abbrev Homology {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (δ : V →ₗ[ZMod 2] V) : Type u :=
  LinearMap.ker δ ⧸ (LinearMap.range δ).comap (LinearMap.ker δ).subtype

/-- Homology of the `r`-th spectral sequence page `(E_r, d_r)`. -/
abbrev PageHomology {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    (F : ℤ → Submodule (ZMod 2) V) (δ : V →ₗ[ZMod 2] V) (hδ2 : δ.comp δ = 0)
    (r : ℕ) : Type u :=
  @Homology (TotalPage F δ r)
    (inferInstance : AddCommGroup (TotalPage F δ r))
    (inferInstance : Module (ZMod 2) (TotalPage F δ r))
    (totalPageDiff F δ hδ2 r)

/-- Complete resolution of MathOverflow 404473 for every Szabo-type mod-2 bigraded complex. -/
theorem main :
    (∀ (n : ℕ) (C : ℤ → ℤ → Type u)
        [∀ h q, AddCommGroup (C h q)] [∀ h q, Module (ZMod 2) (C h q)]
        (S : SzaboDiff n C),
      (Antitone (homFilt C) ∧ Antitone (quantFilt C) ∧ Antitone (halfQuantFilt C)) ∧
      (∀ p : ℤ, (homFilt C p).map (totDiff n C S.d) ≤ homFilt C p ∧
        (quantFilt C p).map (totDiff n C S.d) ≤ quantFilt C p ∧
        (halfQuantFilt C p).map (totDiff n C S.d) ≤ halfQuantFilt C p) ∧
      (∀ (F : ℤ → Submodule (ZMod 2) (Tot C)),
        (F = homFilt C ∨ F = quantFilt C ∨ F = halfQuantFilt C) →
        ∀ r : ℕ,
          (totalPageDiff F (totDiff n C S.d) S.d_sq r).comp
            (totalPageDiff F (totDiff n C S.d) S.d_sq r) = 0 ∧
          Nonempty (PageHomology F (totDiff n C S.d) S.d_sq r ≃ₗ[ZMod 2]
            TotalPage F (totDiff n C S.d) (r + 1))) ∧
      (∀ r : ℕ, 1 ≤ r →
        ∃ e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[ZMod 2]
            TotalPage (quantFilt C) (totDiff n C S.d) (2 * r - 2),
          (∀ x, e (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq r x) =
            totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq (2 * r - 2) (e x)) ∧
          (∀ h q : ℤ,
            (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) r h).map e.toLinearMap =
              pageSlice (quantFilt C) (totDiff n C S.d) (q - 2 * h) (2 * r - 2) q)) ∧
      (∀ r : ℕ, 2 ≤ r →
        totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq (2 * r - 3) = 0 ∧
        ∃ e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[ZMod 2]
            TotalPage (quantFilt C) (totDiff n C S.d) (2 * r - 3),
          ∀ h q : ℤ,
            (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) r h).map e.toLinearMap =
              pageSlice (quantFilt C) (totDiff n C S.d) (q - 2 * h) (2 * r - 3) q) ∧
      (Nonempty (TotalPage (homFilt C) (totDiff n C S.d) 2 ≃ₗ[ZMod 2]
          Homology (khDiff C S.d)) ∧
        Nonempty (TotalPage (quantFilt C) (totDiff n C S.d) 1 ≃ₗ[ZMod 2]
          Homology (khDiff C S.d))) ∧
      (∀ i : ℕ,
        ∃ e : TotalPage (homFilt C) (totDiff n C S.d) (i + 1) ≃ₗ[ZMod 2]
            TotalPage (halfQuantFilt C) (totDiff n C S.d) i,
          (∀ x, e (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq (i + 1) x) =
            totalPageDiff (halfQuantFilt C) (totDiff n C S.d) S.d_sq i (e x)) ∧
          (∀ h q : ℤ,
            (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) (i + 1) h).map e.toLinearMap =
              pageSlice (halfQuantFilt C) (totDiff n C S.d) (q - 2 * h) i (Int.ediv q 2))) ∧
      ((∃ A : Finset (ℤ × ℤ), ∀ a : ℤ × ℤ, a ∉ A → Subsingleton (C a.1 a.2)) →
        ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
          totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq r = 0 ∧
          totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq r = 0 ∧
          Nonempty (TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[ZMod 2]
            Homology (totDiff n C S.d)) ∧
          Nonempty (TotalPage (quantFilt C) (totDiff n C S.d) r ≃ₗ[ZMod 2]
            Homology (totDiff n C S.d))) ∧
      (Module.Finite (ZMod 2) (Tot C) →
        totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 2 ≠ 0 →
        Module.finrank (ZMod 2) (TotalPage (homFilt C) (totDiff n C S.d) 3) <
          Module.finrank (ZMod 2) (TotalPage (quantFilt C) (totDiff n C S.d) 2))) ∧
    (∃ (C : ℤ → ℤ → Type u)
        (_ : ∀ h q, AddCommGroup (C h q)) (_ : ∀ h q, Module (ZMod 2) (C h q))
        (S : SzaboDiff 2 C),
      Module.Finite (ZMod 2) (Tot C) ∧
      (∀ h q : ℤ, (∃ x : C h q, x ≠ 0) → Odd q) ∧
      totalPageDiff (homFilt C) (totDiff 2 C S.d) S.d_sq 2 ≠ 0) := by
  sorry

end OMA.S_mo_404473
