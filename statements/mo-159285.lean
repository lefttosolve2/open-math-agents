import Mathlib

/-!
# A finite characteristic determinant for the stopped Brownian covariance kernels

MathOverflow question 159285 asks for an analytic method for the eigenvalue
equation with a continuous piecewise affine-factor or geometric-factor kernel
proportional to min(s,t) on [0,100]. The question gives the coefficients
symbolically. Source: https://mathoverflow.net/questions/159285/

For either family the nonzero real eigenvalues are exactly the zeros of
det(I - T(λ)), where T has 200 rows and 200 columns. Each entry is a
convergent series of explicit one-dimensional iterated integrals. Every
vector fixed by T recovers a mode, and every integrable mode, even when
the equation holds only almost everywhere, is recovered in this way.
For covariance kernels the positive roots and their eigenspaces supply
the modes for the Karhunen–Loève expansion.

The general statement allows any positive finite number of unit cells
and continuous cell factors. OnGrid expresses the continuous extensions
at their endpoints. For the zero eigenvalue a separate differential and
endpoint test describes all continuous null modes, even for vanishing
coefficients. The geometric specialization takes positive geometric bases.
-/

noncomputable section
namespace OMA.S_mo_159285

section
open Set MeasureTheory

noncomputable def firstMoment (i : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, ((i:ℝ) + s) * v s

noncomputable def zerothMoment (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, v s

end

section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

noncomputable def forcing (G : Fin N → Fin N → ℝ → ℝ) (A B : Fin N → ℝ)
    (j : Fin N) (x : ℝ) : ℝ :=
  ∑ i, G i j x * (if i < j then A i else ((j.val:ℝ)+x)*B i)

end

section
open Set MeasureTheory intervalIntegral TopologicalSpace

noncomputable def volterra (k : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in 0..x, k (x,t) * u t

noncomputable def iterateKernel (k : ℝ × ℝ → ℝ) (h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => h
  | n+1 => volterra k (iterateKernel k h n)

noncomputable def raySum (k : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, iterateKernel k h n x

end

section
open Set MeasureTheory intervalIntegral TopologicalSpace Filter

def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

noncomputable def response (k : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  raySum k h (clipUnit x)

end

section
open Set MeasureTheory intervalIntegral
open scoped BigOperators

variable {N : ℕ}

abbrev MomentIndex (N : ℕ) := Fin N × Bool

noncomputable def cellKernel (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (l : ℝ) (j : Fin N) (p : ℝ × ℝ) : ℝ :=
  -(G j j p.1 / l) * ((p.1-p.2) * F j p.2)

noncomputable def columnForcing (G : Fin N → Fin N → ℝ → ℝ)
    (e : MomentIndex N) (j : Fin N) (x : ℝ) : ℝ :=
  if e.1 < j then (if e.2 then G e.1 j x else 0)
  else if e.2 then 0 else ((j.val:ℝ)+x)*G e.1 j x

noncomputable def column (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (l : ℝ) (e : MomentIndex N) (j : Fin N) : ℝ → ℝ :=
  response (cellKernel F G l j) (fun x => columnForcing G e j x / l)

noncomputable def reconstruct (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (l : ℝ) (v : MomentIndex N → ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  ∑ e, v e * column F G l e j x

end

section
open Set MeasureTheory intervalIntegral Matrix
open scoped BigOperators

variable {N : ℕ}

noncomputable def moments (F : Fin N → ℝ → ℝ) (u : Fin N → ℝ → ℝ) (e : MomentIndex N) : ℝ :=
  if e.2 then firstMoment e.1.val (fun s => F e.1 s * u e.1 s)
  else zerothMoment (fun s => F e.1 s * u e.1 s)

noncomputable def momentMatrix (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (l : ℝ) : Matrix (MomentIndex N) (MomentIndex N) ℝ :=
  fun e d => moments F (column F G l d) e

end

section
open Set MeasureTheory intervalIntegral
open scoped BigOperators

variable {N : ℕ}

def OnGrid (N : ℕ) (K : ℝ × ℝ → ℝ) (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ) : Prop :=
  ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    K ((i.val:ℝ)+s,(j.val:ℝ)+x) = min ((i.val:ℝ)+s) ((j.val:ℝ)+x) * F i s * G i j x

def GlobalEigen (N : ℕ) (K : ℝ × ℝ → ℝ) (l : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∃ t ∈ Icc (0:ℝ) (N:ℝ), f t ≠ 0) ∧
    ∀ t ∈ Icc (0:ℝ) (N:ℝ), (∫ s in (0:ℝ)..(N:ℝ), K (s,t) * f s) = l*f t

noncomputable def slices (N : ℕ) (f : ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ := f ((i.val:ℝ)+x)

noncomputable def assemble (N : ℕ) (K : ℝ × ℝ → ℝ) (u : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∫ s in (0:ℝ)..1, K ((i.val:ℝ)+s,t) * u i s

end

section
open Set MeasureTheory intervalIntegral

variable {N : ℕ}

def NullData (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ) (u : Fin N → ℝ → ℝ) : Prop :=
  ∃ H D : Fin N → ℝ → ℝ,
    (∀ i, H i 0 = 0 ∧ D i 0 = 0 ∧
      (∀ s, HasDerivAt (H i) (D i s) s) ∧
      (∀ s, HasDerivAt (D i) (F i s * u i s) s)) ∧
    ∀ j, ∀ x ∈ Icc (0:ℝ) 1,
      forcing G (fun i => ((i.val:ℝ)+1)*D i 1-H i 1) (fun i => D i 1) j x =
        G j j x * H j x

end

section
open Set MeasureTheory intervalIntegral Filter

def IntegrableEigen (N : ℕ) (K : ℝ × ℝ → ℝ) (l : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 (N:ℝ) ∧ ¬ (f =ᵐ[volume.restrict (Ioc 0 (N:ℝ))] fun _ => 0)
  ∧ (∀ᵐ t ∂volume.restrict (Ioc 0 (N:ℝ)), (∫ s in (0:ℝ)..(N:ℝ), K (s,t)*f s) = l*f t)

end

section
open Set MeasureTheory intervalIntegral

noncomputable def gluedMode {N : ℕ} (K : ℝ × ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (G : Fin N → Fin N → ℝ → ℝ) (l : ℝ) (v : MomentIndex N → ℝ) (t : ℝ) : ℝ :=
  assemble N K (reconstruct F G l v) t / l

def SpectralAnswer (N : ℕ) (K : ℝ × ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (G : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ l : ℝ, l ≠ 0 →
    ((∃ f, IntegrableEigen N K l f) ↔ (1 - momentMatrix F G l).det = 0) ∧
    (∀ v : MomentIndex N → ℝ, v ≠ 0 → (momentMatrix F G l).mulVec v = v →
      GlobalEigen N K l (gluedMode K F G l v)) ∧
    (∀ f, IntegrableEigen N K l f → ∃ v : MomentIndex N → ℝ,
      v ≠ 0 ∧ (momentMatrix F G l).mulVec v = v ∧
      f =ᵐ[volume.restrict (Ioc 0 (N:ℝ))] gluedMode K F G l v)) ∧
  (∀ f : ℝ → ℝ, Continuous f →
    ((∀ t ∈ Icc (0:ℝ) N, (∫ s in (0:ℝ)..(N:ℝ), K (s,t)*f s) = 0) ↔ NullData F G (slices N f)))

def affineIn {N : ℕ} (a b : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ := a i + b i*s

def affineOut {N : ℕ} (c d : Fin N → Fin N → ℝ) (i j : Fin N) (x : ℝ) : ℝ :=
  c i j + d i j * (((j.val:ℝ)+x) - i.val - j.val)

noncomputable def geometricIn {N : ℕ} (a b : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  a i * (b i)^s

noncomputable def geometricOut {N : ℕ} (c d : Fin N → Fin N → ℝ) (i j : Fin N) (x : ℝ) : ℝ :=
  c i j * (d i j)^(((j.val:ℝ)+x) - i.val - j.val)

end

open MeasureTheory intervalIntegral Filter Set
open scoped Topology

theorem main :
    (∀ (N : ℕ), 0 < N → ∀ (K : ℝ × ℝ → ℝ), Continuous K →
      ∀ (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ),
        (∀ i, Continuous (F i)) → (∀ i j, Continuous (G i j)) →
        OnGrid N K F G → SpectralAnswer N K F G) ∧
    (∀ (K : ℝ × ℝ → ℝ), Continuous K →
      ∀ (a b : Fin 100 → ℝ) (c d : Fin 100 → Fin 100 → ℝ),
        OnGrid 100 K (affineIn a b) (affineOut c d) →
        SpectralAnswer 100 K (affineIn a b) (affineOut c d)) ∧
    (∀ (K : ℝ × ℝ → ℝ), Continuous K →
      ∀ (a b : Fin 100 → ℝ) (c d : Fin 100 → Fin 100 → ℝ),
        (∀ i, 0 < b i) → (∀ i j, 0 < d i j) →
        OnGrid 100 K (geometricIn a b) (geometricOut c d) →
        SpectralAnswer 100 K (geometricIn a b) (geometricOut c d)) := by
  sorry

end OMA.S_mo_159285
