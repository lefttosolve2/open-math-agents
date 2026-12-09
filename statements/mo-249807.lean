import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Ultrapowers of $c_0(\ell_1)$ and $\ell_1(c_0)$

Source: https://mathoverflow.net/questions/249807

Are the Banach space ultrapowers of $c_0(\ell_1)$ and $\ell_1(c_0)$ always isomorphic to
complemented subspaces of $C(K, L_1(\mu))$ and $L_1(\mu, C(K))$, respectively, for compact
Hausdorff spaces $K$ and measure spaces $(\Omega, \mu)$?
-/

namespace OMA.S_mo_249807

open Filter MeasureTheory

universe u

/-- The closed subspace $c_0(E) \subseteq \ell_\infty(E)$ of sequences tending to $0$. -/
def c0Submodule (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (lp (fun _ : ℕ => E) ⊤) where
  carrier := { x | Tendsto (fun n => ‖x n‖) atTop (nhds 0) }
  add_mem' {x y} hx hy :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le (x n) (y n))
      ((add_zero (0 : ℝ)) ▸ hx.add hy)
  zero_mem' := tendsto_const_nhds.congr fun _ => norm_zero.symm
  smul_mem' c {x} hx :=
    ((mul_zero ‖c‖) ▸ hx.const_mul ‖c‖).congr fun n => (norm_smul c (x n)).symm

/-- The real Banach space $\ell_1 = \ell_1(\mathbb{N})$. -/
abbrev l1Space : Type := lp (fun _ : ℕ => ℝ) 1

/-- The real Banach space $c_0 = c_0(\mathbb{N})$. -/
abbrev c0Space : Type := ↥(c0Submodule ℝ)

/-- The real Banach space $c_0(\ell_1)$. -/
abbrev c0L1 : Type := ↥(c0Submodule l1Space)

/-- The real Banach space $\ell_1(c_0)$. -/
abbrev l1C0 : Type := lp (fun _ : ℕ => c0Space) 1

/-- The closed subspace of $\ell_\infty(I, X)$ consisting of bounded families whose norms converge
to $0$ along the ultrafilter $U$. -/
def ultraNullSubmodule (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Type u} (U : Ultrafilter I) :
    Submodule ℝ (lp (fun _ : I => X) ⊤) where
  carrier := { f | Tendsto (fun i => ‖f i‖) (U : Filter I) (nhds 0) }
  add_mem' {f g} hf hg :=
    squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_add_le (f i) (g i))
      ((add_zero (0 : ℝ)) ▸ hf.add hg)
  zero_mem' := tendsto_const_nhds.congr fun _ => norm_zero.symm
  smul_mem' c {f} hf :=
    ((mul_zero ‖c‖) ▸ hf.const_mul ‖c‖).congr fun i => (norm_smul c (f i)).symm

/-- The Banach space ultrapower $(X)_U = \ell_\infty(I, X) / \{f : \lim_U \|f_i\| = 0\}$. -/
abbrev BanachUltrapower (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Type u} (U : Ultrafilter I) : Type u :=
  lp (fun _ : I => X) ⊤ ⧸ ultraNullSubmodule X U

/-- A normed space $X$ is isomorphic as a Banach space to a complemented subspace of $Y$: there
exists a closed subspace $M \subseteq Y$, a continuous linear projection $P : Y \to M$ with
$P|_M = \mathrm{id}_M$, and a continuous linear equivalence $X \simeq_L M$. -/
def IsComplementedSubspace (X Y : Type u)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ (M : Submodule ℝ Y), IsClosed (M : Set Y) ∧
    ∃ P : Y →L[ℝ] M, (∀ m : M, P m = m) ∧ Nonempty (X ≃L[ℝ] M)

/-- Every Banach space ultrapower of $c_0(\ell_1)$ is isomorphic to a complemented subspace of
$C(K, L_1(\mu))$ for some compact Hausdorff space $K$ and some measure space $(\Omega, \mu)$. -/
def UltrapowersC0L1Complemented : Prop :=
  ∀ (I : Type u) (U : Ultrafilter I),
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsComplementedSubspace (BanachUltrapower c0L1 U) C(K, Lp ℝ 1 μ)

/-- Every Banach space ultrapower of $\ell_1(c_0)$ is isomorphic to a complemented subspace of
$L_1(\mu, C(K))$ for some measure space $(\Omega, \mu)$ and some compact Hausdorff space $K$. -/
def UltrapowersL1C0Complemented : Prop :=
  ∀ (I : Type u) (U : Ultrafilter I),
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsComplementedSubspace (BanachUltrapower l1C0 U) (Lp C(K, ℝ) 1 μ)

/-- Are the ultrapowers of $c_0(\ell_1)$ and $\ell_1(c_0)$ always isomorphic to complemented
subspaces of $C(K, L_1(\mu))$ and $L_1(\mu, C(K))$, respectively? -/
theorem main : UltrapowersC0L1Complemented.{u} ∧ UltrapowersL1C0Complemented.{u} := by
  sorry

end OMA.S_mo_249807
