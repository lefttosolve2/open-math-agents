import OMAStatements.S_mo_347531
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.NoncommRing

/-!
# Solution to MathOverflow 347531

We prove affirmatively that for every finite-dimensional simple complex Lie algebra `g`, Cartan
subalgebra `h`, and positive root system `Ψ`, there exists a single central element `D ∈ Z(U(g))`
whose Harish-Chandra character map `λ ↦ χ_λ(D)` is injective on the set `Λ⁺` of dominant integral
weights in `h*` (and hence also separates the infinitesimal characters `μ ↦ χ_{μ + ρ}(D)` of all
finite-dimensional simple `g`-modules, since `Λ⁺ + ρ ⊆ Λ⁺`).

Proof outline:
1. Establish the Poincare-Birkhoff-Witt basis of `U(L)` and its degree filtration.
2. Establish Killing-form rationality on the root/weight lattices, Cartan matrix invertibility
   over `ℚ`, finiteness of the Weyl group `W`, and a triangular PBW decomposition of `U(g)`.
3. Construct the unique Harish-Chandra projection `U(g) → U(h)` and its `-ρ`-shifted polynomial
   map `hcPoly : U(g) → MvPolynomial (Fin r) ℂ`, controlling the degree on non-Cartan products.
4. Construct Verma modules `M(μ)`, prove `W`-invariance of `χ_λ` via simple `sl_2` singular
   vectors, and establish finite-dimensionality and `W`-invariant formal characters of `L(μ)`
   (`μ ∈ Λ⁺`) via truncated exponentials `exp(e_j) exp(-f_j) exp(e_j)`, proving that Weyl-orbit
   sums span inside the `ℂ`-span of formal characters.
5. Construct degree-`k` trace central elements `Z_{V, k} ∈ Z(U(g))` with top homogeneous symbol
   `∑_ν (dim V_ν) ⟨λ, ν⟩_κ^k`, prove Harish-Chandra surjectivity onto `W`-invariant polynomials
   via multinomial finite-difference polarization, recover each `⟨λ, ω_i⟩_κ = max_{w ∈ W}
   ⟨w λ, ω_i⟩_κ` on `Λ⁺` from finitely many power sums `∑_{w ∈ W} ⟨w λ, ω_i⟩_κ^k` (`1 ≤ k ≤ 4|W|`),
   and combine the resulting finite family `{Z_a}_{a < n}` into `D = ∑_a t₀^a Z_a ∈ Z(U(g))` by
   choosing `t₀ ∈ ℝ` avoiding the countable union of root sets of the nonzero pairwise difference
   polynomials on `Λ⁺ × Λ⁺`.
-/

open scoped BigOperators

namespace Mo347531

open OMA.S_mo_347531
open LieAlgebra LieModule

universe u

/-! ## Section 1: Elementary Poincare-Birkhoff-Witt theorem for finite-dimensional Lie algebras -/

section PBW

/-- Total degree of a finitely supported multi-index on `Fin n`. -/
def mdeg {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  m.sum (fun _ k => k)

lemma mdeg_zero {n : ℕ} : mdeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [mdeg]

lemma mdeg_add {n : ℕ} (m₁ m₂ : Fin n →₀ ℕ) : mdeg (m₁ + m₂) = mdeg m₁ + mdeg m₂ :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma mdeg_single {n : ℕ} (i : Fin n) (k : ℕ) : mdeg (Finsupp.single i k) = k := by
  simp [mdeg]

/-- Lower bound condition `i ≤ m`: every index in the support of `m` is at least `i`. -/
def mLe {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) : Prop :=
  ∀ j : Fin n, m j ≠ 0 → i ≤ j

instance instDecidableMLe {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) : Decidable (mLe i m) :=
  Fintype.decidableForallFintype

/-- When `¬ mLe i m`, the smallest index in the support of `m` (which is strictly less than `i`). -/
def mMinIdx {n : ℕ} {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m) : Fin n :=
  have hex : ∃ j : Fin n, m j ≠ 0 := by
    rw [mLe] at h
    push Not at h
    rcases h with ⟨j, hj, _⟩
    exact ⟨j, hj⟩
  (m.support.min' (by rcases hex with ⟨j, hj⟩; exact ⟨j, Finsupp.mem_support_iff.mpr hj⟩))

lemma mMinIdx_mem {n : ℕ} {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m) :
    m (mMinIdx h) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)

lemma mMinIdx_le {n : ℕ} {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m)
    {j : Fin n} (hj : m j ≠ 0) : mMinIdx h ≤ j :=
  Finset.min'_le _ j (Finsupp.mem_support_iff.mpr hj)

lemma mMinIdx_lt {n : ℕ} {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m) :
    mMinIdx h < i := by
  rw [mLe] at h
  push Not at h
  rcases h with ⟨j, hj, hji⟩
  exact lt_of_le_of_lt (mMinIdx_le h hj) hji

/-- Erase one copy of `j` from `m` (assuming `m j ≠ 0`). -/
noncomputable def mSub1 {n : ℕ} (m : Fin n →₀ ℕ) (j : Fin n) : Fin n →₀ ℕ :=
  m.update j (m j - 1)

lemma mSub1_add_single {n : ℕ} {m : Fin n →₀ ℕ} {j : Fin n} (hj : m j ≠ 0) :
    mSub1 m j + Finsupp.single j 1 = m := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [mSub1]
    omega
  · simp [mSub1, hkj]

lemma mdeg_mSub1 {n : ℕ} {m : Fin n →₀ ℕ} {j : Fin n} (hj : m j ≠ 0) :
    mdeg (mSub1 m j) + 1 = mdeg m := by
  have h1 := congrArg mdeg (mSub1_add_single hj)
  rwa [mdeg_add, mdeg_single] at h1

lemma mLe_mSub1_of_min {n : ℕ} {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m) :
    mLe (mMinIdx h) (mSub1 m (mMinIdx h)) := by
  intro k hk
  by_cases hkj : k = mMinIdx h
  · exact hkj.symm.le
  · apply mMinIdx_le h
    simpa [mSub1, hkj] using hk

lemma mMinIdx_add_single {n : ℕ} {i j : Fin n} {m : Fin n →₀ ℕ}
    (hjm : mLe j m) (hji : j < i) :
    ∃ h : ¬ mLe i (m + Finsupp.single j 1),
      mMinIdx h = j ∧ mSub1 (m + Finsupp.single j 1) j = m := by
  have hnot : ¬ mLe i (m + Finsupp.single j 1) := by
    intro hle
    have h1 : (m + Finsupp.single j 1 : Fin n →₀ ℕ) j ≠ 0 := by simp
    exact not_lt_of_ge (hle j h1) hji
  refine ⟨hnot, ?_, ?_⟩
  · apply le_antisymm
    · exact mMinIdx_le hnot (by simp)
    · have hmem := mMinIdx_mem hnot
      by_cases hkj : mMinIdx hnot = j
      · exact hkj.symm.le
      · simp [hkj] at hmem
        exact hjm _ hmem
  · ext k
    by_cases hkj : k = j
    · subst hkj; simp [mSub1]
    · simp [mSub1, hkj]

/-- Ordered monomial in `U(L)` attached to `b : Basis (Fin n) ℂ L` and `m : Fin n →₀ ℕ`. -/
noncomputable def pbwMon {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (m : Fin n →₀ ℕ) : UniversalEnvelopingAlgebra ℂ L :=
  ((List.finRange n).map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i) ^ m i)).prod

lemma pbwMon_zero {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) : pbwMon b 0 = 1 := by
  unfold pbwMon
  have h1 : ∀ l : List (Fin n),
      (l.map (fun _ : Fin n => (1 : UniversalEnvelopingAlgebra ℂ L))).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, one_mul, ih]
  simpa only [Finsupp.coe_zero, Pi.zero_apply, pow_zero] using h1 (List.finRange n)

lemma iota_mul_pbwMon_of_mLe {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {i : Fin n} {m : Fin n →₀ ℕ} (h : mLe i m) :
    UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m =
      pbwMon b (m + Finsupp.single i 1) := by
  let f : Fin n → ℕ → UniversalEnvelopingAlgebra ℂ L :=
    fun j k => UniversalEnvelopingAlgebra.ι ℂ (b j) ^ k
  let m₁ : Fin n →₀ ℕ := m + Finsupp.single i 1
  suffices haux : ∀ l : List (Fin n), l.Pairwise (· < ·) → i ∈ l →
      (∀ j ∈ l, j < i → m j = 0) →
      f i 1 * (l.map (fun j => f j (m j))).prod =
        (l.map (fun j => f j (m₁ j))).prod by
    have hsim := haux (List.finRange n) (List.pairwise_lt_finRange n) (List.mem_finRange i)
      (fun j _ hji => by_contra fun hmj => not_lt_of_ge (h j hmj) hji)
    simpa [pbwMon, f, m₁] using hsim
  intro l hpw him hzero
  induction l with
  | nil => cases him
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp him with rfl | hil
    · have htail : l.map (fun j => f j (m₁ j)) = l.map (fun j => f j (m j)) := by
        apply List.map_congr_left
        intro j hj
        have hja : j ≠ i := (ne_of_lt (hpw.1 j hj)).symm
        simp [m₁, hja]
      simp only [List.map_cons, List.prod_cons, htail, ← mul_assoc]
      congr 1
      simp [f, m₁, pow_succ']
    · have hai : a < i := hpw.1 i hil
      have hma : m a = 0 := hzero a List.mem_cons_self hai
      have hne : a ≠ i := ne_of_lt hai
      have hm1a : m₁ a = 0 := by simp [m₁, hma, hne]
      simp only [List.map_cons, List.prod_cons, hm1a, hma, f, pow_zero, one_mul]
      exact ih hpw.2 hil (fun j hj hji => hzero j (List.mem_cons_of_mem a hj) hji)

/-- Degree filtration on `U(L)` spanned by ordered monomials of total degree at most `d`. -/
noncomputable def pbwFilt {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (d : ℕ) : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L) :=
  Submodule.span ℂ {u | ∃ m : Fin n →₀ ℕ, mdeg m ≤ d ∧ u = pbwMon b m}

lemma pbwMon_mem_pbwFilt {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {m : Fin n →₀ ℕ} {d : ℕ} (hd : mdeg m ≤ d) :
    pbwMon b m ∈ pbwFilt b d :=
  Submodule.subset_span ⟨m, hd, rfl⟩

lemma pbwFilt_mono {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    pbwFilt b d₁ ≤ pbwFilt b d₂ :=
  Submodule.span_mono fun _ ⟨m, hm, hu⟩ => ⟨m, hm.trans h, hu⟩

lemma iota_lie_eq {L : Type u} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y =
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x +
        UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
  let _ : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
  have h1 : UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
        UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x :=
    (UniversalEnvelopingAlgebra.ι ℂ).map_lie x y
  rw [h1, add_sub_cancel]

/-- Fundamental PBW reordering step: `ι(b i) * pbwMon b m ≡ pbwMon b (m + e_i) (mod pbwFilt d)`. -/
lemma iota_mul_pbwMon_sub_mem {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) (m : Fin n →₀ ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m -
      pbwMon b (m + Finsupp.single i 1) ∈ pbwFilt b (mdeg m) := by
  suffices hD : ∀ D : ℕ, ∀ (i : Fin n) (m : Fin n →₀ ℕ),
      mdeg m * (n + 1) + i.1 ≤ D →
      UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m -
        pbwMon b (m + Finsupp.single i 1) ∈ pbwFilt b (mdeg m) from
    hD _ i m le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro i m hkey
    by_cases hle : mLe i m
    · rw [iota_mul_pbwMon_of_mLe b hle, sub_self]
      exact Submodule.zero_mem _
    · set j := mMinIdx hle
      have hmj : m j ≠ 0 := mMinIdx_mem hle
      have hji : j < i := mMinIdx_lt hle
      set m' := mSub1 m j
      have hm'eq : m' + Finsupp.single j 1 = m := mSub1_add_single hmj
      have hm'deg : mdeg m' + 1 = mdeg m := mdeg_mSub1 hmj
      have hm'le : mLe j m' := mLe_mSub1_of_min hle
      have hpm : pbwMon b m = UniversalEnvelopingAlgebra.ι ℂ (b j) * pbwMon b m' := by
        rw [iota_mul_pbwMon_of_mLe b hm'le, hm'eq]
      have hpmi : pbwMon b (m + Finsupp.single i 1) =
          UniversalEnvelopingAlgebra.ι ℂ (b j) * pbwMon b (m' + Finsupp.single i 1) := by
        have hle' : mLe j (m' + Finsupp.single i 1) := by
          intro k hk
          by_cases hki : k = i
          · exact hki ▸ hji.le
          · simp [hki] at hk
            exact hm'le k hk
        rw [iota_mul_pbwMon_of_mLe b hle']
        congr 1
        rw [← hm'eq, add_assoc, add_comm (Finsupp.single j 1), ← add_assoc]
      have hcomm : UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m -
          pbwMon b (m + Finsupp.single i 1) =
          UniversalEnvelopingAlgebra.ι ℂ (b j) *
            (UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m' -
              pbwMon b (m' + Finsupp.single i 1)) +
          UniversalEnvelopingAlgebra.ι ℂ ⁅b i, b j⁆ * pbwMon b m' := by
        rw [hpm, hpmi, ← mul_assoc, iota_lie_eq, add_mul, mul_assoc, mul_sub]
        abel
      rw [hcomm]
      apply Submodule.add_mem
      · have hkey1 : mdeg m' * (n + 1) + i.1 < D := by
          have : mdeg m' * (n + 1) + i.1 < mdeg m * (n + 1) + i.1 := by
            rw [← hm'deg, add_mul, one_mul]; omega
          omega
        have hr : UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b m' -
            pbwMon b (m' + Finsupp.single i 1) ∈ pbwFilt b (mdeg m') :=
          ih _ hkey1 i m' le_rfl
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hr
        rintro _ ⟨m'', hm'', rfl⟩
        have hkey2 : mdeg m'' * (n + 1) + j.1 < D := by
          have h1 : mdeg m'' ≤ mdeg m := hm''.trans (by omega)
          have h2 : mdeg m'' * (n + 1) ≤ mdeg m * (n + 1) := Nat.mul_le_mul_right _ h1
          have h3 : j.1 < i.1 := hji
          omega
        have hsub := ih _ hkey2 j m'' le_rfl
        have h1 : UniversalEnvelopingAlgebra.ι ℂ (b j) * pbwMon b m'' -
            pbwMon b (m'' + Finsupp.single j 1) ∈ pbwFilt b (mdeg m) :=
          pbwFilt_mono b (hm''.trans (by omega)) hsub
        have h2 : pbwMon b (m'' + Finsupp.single j 1) ∈ pbwFilt b (mdeg m) :=
          pbwMon_mem_pbwFilt b (by rw [mdeg_add, mdeg_single]; omega)
        simpa using Submodule.add_mem _ h1 h2
      · rw [← b.sum_repr ⁅b i, b j⁆, map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul, smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        have hkey3 : mdeg m' * (n + 1) + k.1 < D := by
          have hk : k.1 < n := k.2
          have h1 : mdeg m' * (n + 1) + k.1 < (mdeg m' + 1) * (n + 1) := by
            rw [add_mul, one_mul]; omega
          rw [hm'deg] at h1
          omega
        have hsub := pbwFilt_mono b (by omega : mdeg m' ≤ mdeg m) (ih _ hkey3 k m' le_rfl)
        have h2 : pbwMon b (m' + Finsupp.single k 1) ∈ pbwFilt b (mdeg m) :=
          pbwMon_mem_pbwFilt b (by rw [mdeg_add, mdeg_single]; omega)
        simpa using Submodule.add_mem _ hsub h2

lemma iota_mul_mem_pbwFilt {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (x : L) {d : ℕ}
    {u : UniversalEnvelopingAlgebra ℂ L} (hu : u ∈ pbwFilt b d) :
    UniversalEnvelopingAlgebra.ι ℂ x * u ∈ pbwFilt b (d + 1) := by
  rw [← b.sum_repr x, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun y z _ _ hy hz => by rw [mul_add]; exact Submodule.add_mem _ hy hz)
    (fun c y _ hy => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy) hu
  rintro _ ⟨m, hm, rfl⟩
  have h1 := pbwFilt_mono b (hm.trans (Nat.le_succ d)) (iota_mul_pbwMon_sub_mem b i m)
  have h2 : pbwMon b (m + Finsupp.single i 1) ∈ pbwFilt b (d + 1) :=
    pbwMon_mem_pbwFilt b (by rw [mdeg_add, mdeg_single]; omega)
  simpa using Submodule.add_mem _ h1 h2

lemma pbw_ad_gen {L : Type u} [LieRing L] [LieAlgebra ℂ L] :
    Algebra.adjoin ℂ (Set.range (UniversalEnvelopingAlgebra.ι ℂ (L := L))) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let S := Algebra.adjoin ℂ (Set.range (UniversalEnvelopingAlgebra.ι ℂ (L := L)))
  let _ : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing S := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
  let f : L →ₗ⁅ℂ⁆ S :=
    { toLinearMap :=
        { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add _ x y)
          map_smul' := fun c x => Subtype.ext (map_smul _ c x) }
      map_lie' := fun {x y} => Subtype.ext ((UniversalEnvelopingAlgebra.ι ℂ).map_lie x y) }
  let F : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] S := UniversalEnvelopingAlgebra.lift ℂ f
  have hcomp : S.val.comp F = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ L) := by
    apply (UniversalEnvelopingAlgebra.lift ℂ).symm.injective
    ext x
    change S.val (F (UniversalEnvelopingAlgebra.ι ℂ x)) = UniversalEnvelopingAlgebra.ι ℂ x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hu : (S.val.comp F) u = u := AlgHom.congr_fun hcomp u
  rw [← hu]
  exact (F u).2

lemma pbw_span_eq_top {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    Submodule.span ℂ (Set.range (pbwMon b)) = ⊤ := by
  let M : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    Submodule.span ℂ (Set.range (pbwMon b))
  have hfilt : ∀ d, pbwFilt b d ≤ M := fun d =>
    Submodule.span_mono fun _ ⟨m, _, hu⟩ => ⟨m, hu.symm⟩
  have h1 : (1 : UniversalEnvelopingAlgebra ℂ L) ∈ M :=
    Submodule.subset_span ⟨0, pbwMon_zero b⟩
  have hmul_iota : ∀ x : L, ∀ u ∈ M, UniversalEnvelopingAlgebra.ι ℂ x * u ∈ M := by
    intro x u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz => by rw [mul_add]; exact M.add_mem hy hz)
      (fun c y _ hy => by rw [mul_smul_comm]; exact M.smul_mem c hy) hu
    rintro _ ⟨m, rfl⟩
    exact hfilt (mdeg m + 1) (iota_mul_mem_pbwFilt b x (pbwMon_mem_pbwFilt b le_rfl))
  let A : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    { carrier := {a | ∀ u ∈ M, a * u ∈ M}
      mul_mem' := fun {a₁ a₂} h₁ h₂ u hu => by rw [mul_assoc]; exact h₁ _ (h₂ _ hu)
      one_mem' := fun u hu => by simpa using hu
      add_mem' := fun {a₁ a₂} h₁ h₂ u hu => by rw [add_mul]; exact M.add_mem (h₁ _ hu) (h₂ _ hu)
      algebraMap_mem' := fun c u hu => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact M.smul_mem c hu }
  have htop : A = ⊤ := by
    rw [eq_top_iff, ← pbw_ad_gen (L := L), Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact hmul_iota x
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ A := htop.symm ▸ Algebra.mem_top
  simpa using ha 1 h1

/-- Multi-index counting occurrences in a list of basis indices. -/
noncomputable def listCounts {n : ℕ} : List (Fin n) → (Fin n →₀ ℕ)
  | [] => 0
  | i :: xs => listCounts xs + Finsupp.single i 1

lemma mdeg_listCounts {n : ℕ} (xs : List (Fin n)) : mdeg (listCounts xs) = xs.length := by
  induction xs with
  | nil => simp [listCounts, mdeg_zero]
  | cons i xs ih => simp [listCounts, mdeg_add, mdeg_single, ih]

lemma prod_iota_mem_pbwFilt {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (xs : List L) :
    (xs.map (fun x => UniversalEnvelopingAlgebra.ι ℂ x)).prod ∈ pbwFilt b xs.length := by
  induction xs with
  | nil =>
    simpa [← pbwMon_zero b] using pbwMon_mem_pbwFilt b (m := 0) (by simp [mdeg_zero])
  | cons x xs ih =>
    simpa using iota_mul_mem_pbwFilt b x ih

lemma prod_iota_basis_sub_mem {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    ∀ (xs : List (Fin n)), xs ≠ [] →
      (xs.map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i))).prod -
        pbwMon b (listCounts xs) ∈ pbwFilt b (xs.length - 1)
  | [], h => absurd rfl h
  | [i], _ => by
    have hle : mLe i 0 := fun _ hj => absurd rfl hj
    have h1 := iota_mul_pbwMon_of_mLe b hle
    rw [pbwMon_zero, mul_one, zero_add] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      listCounts, zero_add, h1, sub_self, List.length_singleton, tsub_self, Submodule.zero_mem]
  | i :: j :: xs, _ => by
    have ih := prod_iota_basis_sub_mem b (j :: xs) (List.cons_ne_nil j xs)
    set ys := j :: xs
    have hdecomp :
        UniversalEnvelopingAlgebra.ι ℂ (b i) *
            (ys.map (fun k => UniversalEnvelopingAlgebra.ι ℂ (b k))).prod -
          pbwMon b (listCounts ys + Finsupp.single i 1) =
        UniversalEnvelopingAlgebra.ι ℂ (b i) *
            ((ys.map (fun k => UniversalEnvelopingAlgebra.ι ℂ (b k))).prod -
              pbwMon b (listCounts ys)) +
        (UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMon b (listCounts ys) -
          pbwMon b (listCounts ys + Finsupp.single i 1)) := by
      rw [mul_sub]; abel
    change UniversalEnvelopingAlgebra.ι ℂ (b i) *
        (ys.map (fun k => UniversalEnvelopingAlgebra.ι ℂ (b k))).prod -
      pbwMon b (listCounts ys + Finsupp.single i 1) ∈ pbwFilt b ys.length
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · have hlen : ys.length - 1 + 1 = ys.length := by simp [ys]
      rw [← hlen]
      exact iota_mul_mem_pbwFilt b (b i) ih
    · have hdeg := iota_mul_pbwMon_sub_mem b i (listCounts ys)
      rwa [mdeg_listCounts] at hdeg

/-- Polynomial degree predicate: all monomials in `p` have total degree at most `d`. -/
def polyDegLe {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, mdeg m ≤ d

lemma polyDegLe_zero {n : ℕ} (d : ℕ) : polyDegLe (0 : MvPolynomial (Fin n) ℂ) d := by
  intro m hm; simp at hm

lemma polyDegLe_mono {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hp : polyDegLe p d₁) (h : d₁ ≤ d₂) : polyDegLe p d₂ :=
  fun m hm => (hp m hm).trans h

lemma polyDegLe_add {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : polyDegLe p d) (hq : polyDegLe q d) : polyDegLe (p + q) d := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

lemma polyDegLe_smul {n : ℕ} (c : ℂ) {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : polyDegLe p d) : polyDegLe (c • p) d :=
  fun m hm => hp m (MvPolynomial.support_smul hm)

lemma polyDegLe_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ)
    {d : ℕ} (hf : ∀ a ∈ s, polyDegLe (f a) d) : polyDegLe (∑ a ∈ s, f a) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyDegLe_zero d
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact polyDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma polyDegLe_monomial {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) {d : ℕ} (hd : mdeg m ≤ d) :
    polyDegLe (MvPolynomial.monomial m c) d := by
  intro m' hm'
  have h1 : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  exact h1 ▸ hd

/-- Humphreys' polynomial action realizing the PBW basis on `MvPolynomial (Fin n) ℂ`, defined by
well-founded recursion on `mdeg m * (n + 1) + i.1`. -/
noncomputable def pbwActAux {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    ∀ (key : ℕ) (i : Fin n) (m : Fin n →₀ ℕ),
      mdeg m * (n + 1) + i.1 = key →
      {p : MvPolynomial (Fin n) ℂ // polyDegLe p (mdeg m + 1)} :=
  fun key =>
    Nat.strongRecOn key fun key rec i m hkey =>
      if hle : mLe i m then
        ⟨MvPolynomial.monomial (m + Finsupp.single i 1) 1,
          polyDegLe_monomial _ _ (by rw [mdeg_add, mdeg_single])⟩
      else
        let j := mMinIdx hle
        have hmj : m j ≠ 0 := mMinIdx_mem hle
        have hji : j < i := mMinIdx_lt hle
        let m' := mSub1 m j
        have hm'deg : mdeg m' + 1 = mdeg m := mdeg_mSub1 hmj
        have hk1 : mdeg m' * (n + 1) + i.1 < key := by
          rw [← hkey, ← hm'deg, add_mul, one_mul]; omega
        let p1 := rec _ hk1 i m' rfl
        let term1 : MvPolynomial (Fin n) ℂ :=
          ∑ m'' ∈ p1.1.support.attach,
            p1.1.coeff m''.1 •
              (rec (mdeg m''.1 * (n + 1) + j.1)
                (by
                  have hd : mdeg m''.1 ≤ mdeg m := by
                    have := p1.2 m''.1 m''.2; omega
                  have hmul : mdeg m''.1 * (n + 1) ≤ mdeg m * (n + 1) :=
                    Nat.mul_le_mul_right _ hd
                  have hjlt : j.1 < i.1 := hji
                  omega) j m''.1 rfl).1
        let term2 : MvPolynomial (Fin n) ℂ :=
          ∑ k : Fin n,
            b.repr ⁅b i, b j⁆ k •
              (rec (mdeg m' * (n + 1) + k.1)
                (by
                  have hklt : k.1 < n := k.2
                  have hlt : mdeg m' * (n + 1) + k.1 < (mdeg m' + 1) * (n + 1) := by
                    rw [add_mul, one_mul]; omega
                  rw [hm'deg] at hlt; omega) k m' rfl).1
        ⟨term1 + term2, by
          apply polyDegLe_add
          · refine polyDegLe_sum _ _ fun m'' _ => polyDegLe_smul _ ?_
            have hd : mdeg m''.1 ≤ mdeg m := by have := p1.2 m''.1 m''.2; omega
            exact polyDegLe_mono (rec _ _ j m''.1 rfl).2 (by omega)
          · refine polyDegLe_sum _ _ fun k _ => polyDegLe_smul _ ?_
            exact polyDegLe_mono (rec _ _ k m' rfl).2 (by omega)⟩

/-- Linear extension of `pbwActAux` to an endomorphism of `MvPolynomial (Fin n) ℂ`. -/
noncomputable def pbwAct {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) :
    Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  (MvPolynomial.basisMonomials (Fin n) ℂ).constr ℂ fun m : Fin n →₀ ℕ =>
    (pbwActAux b (mdeg m * (n + 1) + i.1) i m rfl).1

lemma pbwAct_monomial {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) (m : Fin n →₀ ℕ) :
    pbwAct b i (MvPolynomial.monomial m 1) =
      (pbwActAux b (mdeg m * (n + 1) + i.1) i m rfl).1 := by
  have h := (MvPolynomial.basisMonomials (Fin n) ℂ).constr_basis ℂ
    (fun m' : Fin n →₀ ℕ => (pbwActAux b (mdeg m' * (n + 1) + i.1) i m' rfl).1) m
  simpa [pbwAct] using h

lemma pbwAct_apply_eq_sum {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    pbwAct b i p =
      ∑ m ∈ p.support, p.coeff m • pbwAct b i (MvPolynomial.monomial m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m 1 := by
    simp [MvPolynomial.smul_monomial]
  rw [h1, map_smul]

/-- Linear extension `x ↦ ∑ i, (b.repr x i) • pbwAct b i`. -/
noncomputable def pbwRhoLin {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) : L →ₗ[ℂ] Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  b.constr ℂ (pbwAct b)

lemma pbwRhoLin_basis {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) :
    pbwRhoLin b (b i) = pbwAct b i :=
  b.constr_basis ℂ (pbwAct b) i

lemma pbwAct_of_mLe {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {i : Fin n} {m : Fin n →₀ ℕ} (h : mLe i m) :
    pbwAct b i (MvPolynomial.monomial m 1) =
      MvPolynomial.monomial (m + Finsupp.single i 1) 1 := by
  rw [pbwAct_monomial, pbwActAux, Nat.strongRecOn, WellFounded.fix_eq, dif_pos h]

lemma pbwAct_of_not_mLe {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {i : Fin n} {m : Fin n →₀ ℕ} (h : ¬ mLe i m) :
    pbwAct b i (MvPolynomial.monomial m 1) =
      pbwAct b (mMinIdx h) (pbwAct b i (MvPolynomial.monomial (mSub1 m (mMinIdx h)) 1)) +
        pbwRhoLin b ⁅b i, b (mMinIdx h)⁆ (MvPolynomial.monomial (mSub1 m (mMinIdx h)) 1) := by
  rw [pbwAct_monomial, pbwActAux, Nat.strongRecOn, WellFounded.fix_eq, dif_neg h]
  dsimp only
  congr 1
  · set q := (pbwActAux b (mdeg (mSub1 m (mMinIdx h)) * (n + 1) + i.1) i
        (mSub1 m (mMinIdx h)) rfl).1
    have hrhs : pbwAct b (mMinIdx h)
        (pbwAct b i (MvPolynomial.monomial (mSub1 m (mMinIdx h)) 1)) =
        ∑ m'' ∈ q.support.attach,
          q.coeff m''.1 •
            (pbwActAux b (mdeg m''.1 * (n + 1) + (mMinIdx h).1) (mMinIdx h) m''.1 rfl).1 := by
      rw [pbwAct_monomial]
      change pbwAct b (mMinIdx h) q = _
      rw [pbwAct_apply_eq_sum, ← Finset.sum_attach (s := q.support)]
      exact Finset.sum_congr rfl fun m'' _ => by rw [pbwAct_monomial]
    rw [hrhs]; rfl
  · have hrhs : pbwRhoLin b ⁅b i, b (mMinIdx h)⁆
          (MvPolynomial.monomial (mSub1 m (mMinIdx h)) 1) =
        ∑ k : Fin n, b.repr ⁅b i, b (mMinIdx h)⁆ k •
          (pbwActAux b (mdeg (mSub1 m (mMinIdx h)) * (n + 1) + k.1) k
            (mSub1 m (mMinIdx h)) rfl).1 := by
      conv_lhs => rw [← b.sum_repr ⁅b i, b (mMinIdx h)⁆]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, pbwRhoLin_basis, pbwAct_monomial]
    rw [hrhs]; rfl

lemma pbwAct_add_single_of_lt {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) {i j : Fin n} {m : Fin n →₀ ℕ}
    (hjm : mLe j m) (hji : j < i) :
    pbwAct b i (pbwAct b j (MvPolynomial.monomial m 1)) =
      pbwAct b j (pbwAct b i (MvPolynomial.monomial m 1)) +
        pbwRhoLin b ⁅b i, b j⁆ (MvPolynomial.monomial m 1) := by
  rw [pbwAct_of_mLe b hjm]
  rcases mMinIdx_add_single hjm hji with ⟨hnot, hmin, hsub⟩
  rw [pbwAct_of_not_mLe b hnot, hmin, hsub]

lemma pbwAct_degLe {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : polyDegLe p d) : polyDegLe (pbwAct b i p) (d + 1) := by
  rw [pbwAct_apply_eq_sum]
  refine polyDegLe_sum _ _ fun m hm => polyDegLe_smul _ ?_
  rw [pbwAct_monomial]
  exact polyDegLe_mono (pbwActAux b _ i m rfl).2 (Nat.succ_le_succ (hp m hm))

lemma pbwAct_sub_monomial_degLe {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i : Fin n) (m : Fin n →₀ ℕ) :
    polyDegLe (pbwAct b i (MvPolynomial.monomial m 1) -
      MvPolynomial.monomial (m + Finsupp.single i 1) 1) (mdeg m) := by
  suffices hD : ∀ D : ℕ, ∀ m : Fin n →₀ ℕ, mdeg m = D →
      polyDegLe (pbwAct b i (MvPolynomial.monomial m 1) -
        MvPolynomial.monomial (m + Finsupp.single i 1) 1) (mdeg m) from
    hD _ m rfl
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro m hmD
    by_cases hle : mLe i m
    · rw [pbwAct_of_mLe b hle, sub_self]
      exact polyDegLe_zero _
    · set j := mMinIdx hle
      have hmj : m j ≠ 0 := mMinIdx_mem hle
      have hji : j < i := mMinIdx_lt hle
      set m' := mSub1 m j
      have hm'eq : m' + Finsupp.single j 1 = m := mSub1_add_single hmj
      have hm'deg : mdeg m' + 1 = mdeg m := mdeg_mSub1 hmj
      have hm'le : mLe j m' := mLe_mSub1_of_min hle
      have hle' : mLe j (m' + Finsupp.single i 1) := by
        intro k hk
        by_cases hki : k = i
        · exact hki ▸ hji.le
        · simp [hki] at hk; exact hm'le k hk
      have hmon : pbwAct b j (MvPolynomial.monomial (m' + Finsupp.single i 1) 1) =
          MvPolynomial.monomial (m + Finsupp.single i 1) 1 := by
        rw [pbwAct_of_mLe b hle']
        have hidx : m' + Finsupp.single i 1 + Finsupp.single j 1 = m + Finsupp.single i 1 := by
          rw [← hm'eq, add_assoc, add_comm (Finsupp.single i 1), ← add_assoc]
        rw [hidx]
      rw [pbwAct_of_not_mLe b hle, ← hmon]
      have heq : pbwAct b j (pbwAct b i (MvPolynomial.monomial m' 1)) +
            pbwRhoLin b ⁅b i, b j⁆ (MvPolynomial.monomial m' 1) -
            pbwAct b j (MvPolynomial.monomial (m' + Finsupp.single i 1) 1) =
          pbwAct b j (pbwAct b i (MvPolynomial.monomial m' 1) -
            MvPolynomial.monomial (m' + Finsupp.single i 1) 1) +
            pbwRhoLin b ⁅b i, b j⁆ (MvPolynomial.monomial m' 1) := by
        rw [map_sub]; abel
      rw [heq, ← hm'deg]
      apply polyDegLe_add
      · exact pbwAct_degLe b j (ih (mdeg m') (by omega) m' rfl)
      · rw [← b.sum_repr ⁅b i, b j⁆]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pbwRhoLin_basis]
        refine polyDegLe_sum _ _ fun k _ => polyDegLe_smul _ ?_
        exact pbwAct_degLe b k (polyDegLe_monomial m' 1 le_rfl)

/-- Jacobi commutation check for Humphreys' polynomial action. -/
lemma pbwAct_comm {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (i j : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    pbwAct b i (pbwAct b j p) - pbwAct b j (pbwAct b i p) =
      pbwRhoLin b ⁅b i, b j⁆ p := by
  suffices hD : ∀ D : ℕ, ∀ (m : Fin n →₀ ℕ), mdeg m ≤ D → ∀ (i j : Fin n),
      pbwAct b i (pbwAct b j (MvPolynomial.monomial m 1)) -
        pbwAct b j (pbwAct b i (MvPolynomial.monomial m 1)) =
      pbwRhoLin b ⁅b i, b j⁆ (MvPolynomial.monomial m 1) by
    rw [p.as_sum, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m 1 := by
      simp [MvPolynomial.smul_monomial]
    rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, hD (mdeg m) m le_rfl]
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    have ihPoly : ∀ {d : ℕ}, d < D → ∀ (q : MvPolynomial (Fin n) ℂ), polyDegLe q d →
        ∀ (x y : L),
          pbwRhoLin b x (pbwRhoLin b y q) - pbwRhoLin b y (pbwRhoLin b x q) =
            pbwRhoLin b ⁅x, y⁆ q := by
      intro d hd q hq x y
      have hbasis : ∀ (a c : Fin n),
          pbwAct b a (pbwAct b c q) - pbwAct b c (pbwAct b a q) =
            pbwRhoLin b ⁅b a, b c⁆ q := by
        intro a c
        conv_lhs => rw [q.as_sum]
        conv_rhs => rw [q.as_sum]
        simp only [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h1 : MvPolynomial.monomial m (q.coeff m) =
            q.coeff m • MvPolynomial.monomial m 1 := by
          simp [MvPolynomial.smul_monomial]
        rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub,
          ih d hd m (hq m hm) a c]
      have hbilin : ∀ (x' y' : L),
          (∀ a c : Fin n, pbwAct b a (pbwAct b c q) - pbwAct b c (pbwAct b a q) =
            pbwRhoLin b ⁅b a, b c⁆ q) →
          pbwRhoLin b x' (pbwRhoLin b y' q) - pbwRhoLin b y' (pbwRhoLin b x' q) =
            pbwRhoLin b ⁅x', y'⁆ q := by
        intro x' y' hb
        conv_lhs => rw [← b.sum_repr x', ← b.sum_repr y']
        conv_rhs => rw [← b.sum_repr x', ← b.sum_repr y']
        simp only [map_sum, map_smul, lie_sum, sum_lie, lie_smul, smul_lie,
          LinearMap.sum_apply, LinearMap.smul_apply, pbwRhoLin_basis, Finset.smul_sum]
        rw [Finset.sum_comm (f := fun a c : Fin n =>
            b.repr x' a • b.repr y' c • pbwAct b c (pbwAct b a q)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_comm (b.repr x' c) (b.repr y' a), ← smul_sub, ← smul_sub, hb c a]
      exact hbilin x y hbasis
    have stepCase : ∀ (a c : Fin n) (m : Fin n →₀ ℕ),
        mdeg m ≤ D → c < a →
        pbwAct b a (pbwAct b c (MvPolynomial.monomial m 1)) -
          pbwAct b c (pbwAct b a (MvPolynomial.monomial m 1)) =
        pbwRhoLin b ⁅b a, b c⁆ (MvPolynomial.monomial m 1) := by
      intro a c m hmD hca
      by_cases hle : mLe c m
      · rw [pbwAct_add_single_of_lt b hle hca, add_sub_cancel_left]
      · set k := mMinIdx hle
        have hmk : m k ≠ 0 := mMinIdx_mem hle
        have hkc : k < c := mMinIdx_lt hle
        have hka : k < a := hkc.trans hca
        set m' := mSub1 m k
        have hm'eq : m' + Finsupp.single k 1 = m := mSub1_add_single hmk
        have hm'deg : mdeg m' + 1 = mdeg m := mdeg_mSub1 hmk
        have hm'lt : mdeg m' < D := by omega
        have hm'le : mLe k m' := mLe_mSub1_of_min hle
        let u := MvPolynomial.monomial m' (1 : ℂ)
        have hcm : pbwAct b c (MvPolynomial.monomial m 1) =
            pbwAct b k (pbwAct b c u) + pbwRhoLin b ⁅b c, b k⁆ u := by
          rw [← hm'eq, ← pbwAct_of_mLe b hm'le, pbwAct_add_single_of_lt b hm'le hkc]
        have ham : pbwAct b a (MvPolynomial.monomial m 1) =
            pbwAct b k (pbwAct b a u) + pbwRhoLin b ⁅b a, b k⁆ u := by
          rw [← hm'eq, ← pbwAct_of_mLe b hm'le, pbwAct_add_single_of_lt b hm'le hka]
        have swapOn : ∀ (p q : Fin n), k < p → k < q →
            pbwAct b p (pbwAct b k (pbwAct b q u)) =
              pbwAct b k (pbwAct b p (pbwAct b q u)) +
                pbwRhoLin b ⁅b p, b k⁆ (pbwAct b q u) := by
          intro p q hkp hkq
          set r := pbwAct b q u - MvPolynomial.monomial (m' + Finsupp.single q 1) 1
          have hr : polyDegLe r (mdeg m') := pbwAct_sub_monomial_degLe b q m'
          have hqu : pbwAct b q u = MvPolynomial.monomial (m' + Finsupp.single q 1) 1 + r := by
            simp [r]
          have hle_q : mLe k (m' + Finsupp.single q 1) := by
            intro t ht
            by_cases htq : t = q
            · exact htq ▸ hkq.le
            · simp [htq] at ht; exact hm'le t ht
          have h1 := pbwAct_add_single_of_lt b hle_q hkp
          have h2 := ihPoly hm'lt r hr (b p) (b k)
          simp only [pbwRhoLin_basis] at h2
          rw [hqu, map_add, map_add, map_add, map_add, map_add, h1, sub_eq_iff_eq_add'.mp h2]
          abel
        have hswap1 := swapOn a c hka hkc
        have hswap2 := swapOn c a hkc hka
        have hu_deg : polyDegLe u (mdeg m') := polyDegLe_monomial m' 1 le_rfl
        have hcomm_ac : pbwAct b a (pbwAct b c u) - pbwAct b c (pbwAct b a u) =
            pbwRhoLin b ⁅b a, b c⁆ u := ih (mdeg m') hm'lt m' le_rfl a c
        have hcomm_a_ck : pbwAct b a (pbwRhoLin b ⁅b c, b k⁆ u) -
            pbwRhoLin b ⁅b c, b k⁆ (pbwAct b a u) =
            pbwRhoLin b ⁅b a, ⁅b c, b k⁆⁆ u := by
          simpa [pbwRhoLin_basis] using ihPoly hm'lt u hu_deg (b a) ⁅b c, b k⁆
        have hcomm_c_ak : pbwAct b c (pbwRhoLin b ⁅b a, b k⁆ u) -
            pbwRhoLin b ⁅b a, b k⁆ (pbwAct b c u) =
            pbwRhoLin b ⁅b c, ⁅b a, b k⁆⁆ u := by
          simpa [pbwRhoLin_basis] using ihPoly hm'lt u hu_deg (b c) ⁅b a, b k⁆
        have hjac : ⁅b a, ⁅b c, b k⁆⁆ - ⁅b c, ⁅b a, b k⁆⁆ = ⁅⁅b a, b c⁆, b k⁆ := by
          rw [leibniz_lie (b a) (b c) (b k), add_sub_cancel_right]
        have hlift : ∀ x : L,
            pbwAct b k (pbwRhoLin b x u) + pbwRhoLin b ⁅x, b k⁆ u =
              pbwRhoLin b x (MvPolynomial.monomial m 1) := by
          intro x
          have hku : pbwAct b k u = MvPolynomial.monomial m 1 := by
            rw [pbwAct_of_mLe b hm'le, hm'eq]
          rw [← hku]
          have hx := ihPoly hm'lt u hu_deg x (b k)
          rw [pbwRhoLin_basis] at hx
          rw [← hx]; abel
        rw [hcm, ham, map_add, map_add, hswap1, hswap2]
        have hcomb :
            (pbwAct b k (pbwAct b a (pbwAct b c u)) +
              pbwRhoLin b ⁅b a, b k⁆ (pbwAct b c u) +
              pbwAct b a (pbwRhoLin b ⁅b c, b k⁆ u)) -
            (pbwAct b k (pbwAct b c (pbwAct b a u)) +
              pbwRhoLin b ⁅b c, b k⁆ (pbwAct b a u) +
              pbwAct b c (pbwRhoLin b ⁅b a, b k⁆ u)) =
            pbwAct b k (pbwAct b a (pbwAct b c u) - pbwAct b c (pbwAct b a u)) +
              ((pbwAct b a (pbwRhoLin b ⁅b c, b k⁆ u) -
                pbwRhoLin b ⁅b c, b k⁆ (pbwAct b a u)) -
               (pbwAct b c (pbwRhoLin b ⁅b a, b k⁆ u) -
                pbwRhoLin b ⁅b a, b k⁆ (pbwAct b c u))) := by
          rw [map_sub]; abel
        rw [hcomb, hcomm_ac, hcomm_a_ck, hcomm_c_ak, ← LinearMap.sub_apply, ← map_sub,
          hjac, hlift]
    intro m hmD i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact stepCase i j m hmD hji
    · simp
    · have h1 := stepCase j i m hmD hij
      rw [show ⁅b i, b j⁆ = -⁅b j, b i⁆ from (lie_skew (b i) (b j)).symm, map_neg, LinearMap.neg_apply, ← h1]
      abel

/-- Algebra representation of `U(L)` on `MvPolynomial (Fin n) ℂ` extending `pbwRhoLin b`. -/
noncomputable def pbwAlgRep {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  letI : LieRing (Module.End ℂ (MvPolynomial (Fin n) ℂ)) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ (MvPolynomial (Fin n) ℂ)) :=
    LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := pbwRhoLin b
      map_lie' := fun {x y} => LinearMap.ext fun p => by
        change pbwRhoLin b ⁅x, y⁆ p =
          pbwRhoLin b x (pbwRhoLin b y p) - pbwRhoLin b y (pbwRhoLin b x p)
        symm
        conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
        conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
        simp only [map_sum, map_smul, lie_sum, sum_lie, lie_smul, smul_lie,
          LinearMap.sum_apply, LinearMap.smul_apply, pbwRhoLin_basis, Finset.smul_sum]
        rw [Finset.sum_comm (f := fun i j : Fin n =>
            b.repr x i • b.repr y j • pbwAct b j (pbwAct b i p)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm (b.repr x j) (b.repr y i), ← smul_sub, ← smul_sub, pbwAct_comm] }

lemma pbwAlgRep_pbwMon_one {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (m : Fin n →₀ ℕ) :
    pbwAlgRep b (pbwMon b m) 1 = MvPolynomial.monomial m 1 := by
  have pow_act : ∀ (i : Fin n) (k : ℕ) (m₀ : Fin n →₀ ℕ), mLe i m₀ →
      (pbwAct b i ^ k) (MvPolynomial.monomial m₀ 1) =
        MvPolynomial.monomial (m₀ + Finsupp.single i k) 1 := by
    intro i k m₀ hm₀
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pbwAct_of_mLe]
      · congr 1
        rw [add_assoc, ← Finsupp.single_add]
      · intro j hj
        by_cases hji : j = i
        · exact hji.symm.le
        · simp [hji] at hj; exact hm₀ j hj
  have list_act : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      pbwAlgRep b ((l.map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i) ^ m i)).prod) 1 =
        MvPolynomial.monomial (l.foldr (fun i acc => acc + Finsupp.single i (m i)) 0) 1 := by
    intro l hpw
    induction l with
    | nil => simp [MvPolynomial.monomial_zero']
    | cons a l ih =>
      rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, List.prod_cons, map_mul, map_pow, Module.End.mul_apply,
        List.foldr_cons]
      have hact : pbwAlgRep b (UniversalEnvelopingAlgebra.ι ℂ (b a)) = pbwAct b a := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) (UniversalEnvelopingAlgebra.ι ℂ (b a)) = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        exact pbwRhoLin_basis b a
      rw [hact, ih hpw.2, pow_act]
      intro j hj
      have hmem : ∀ (l' : List (Fin n)),
          (l'.foldr (fun i acc => acc + Finsupp.single i (m i)) (0 : Fin n →₀ ℕ)) j ≠ 0 →
          j ∈ l' := by
        intro l'; induction l' with
        | nil => simp
        | cons c l' ihl =>
          simp only [List.foldr_cons, Finsupp.coe_add, Pi.add_apply]
          intro hne
          by_cases hjc : j = c
          · exact hjc ▸ List.mem_cons_self
          · simp [hjc] at hne
            exact List.mem_cons_of_mem c (ihl hne)
      exact (hpw.1 j (hmem l hj)).le
  have hres := list_act (List.finRange n) (List.pairwise_lt_finRange n)
  rw [pbwMon, hres]
  have heqm : (List.finRange n).foldr (fun i acc => acc + Finsupp.single i (m i)) 0 = m := by
    ext j
    have hfold : ∀ (l : List (Fin n)), l.Nodup →
        (l.foldr (fun i acc => acc + Finsupp.single i (m i)) (0 : Fin n →₀ ℕ)) j =
          if j ∈ l then m j else 0 := by
      intro l hnd; induction l with
      | nil => simp
      | cons c l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, Finsupp.coe_add, Pi.add_apply, ih hnd.2]
        by_cases hjc : j = c
        · subst hjc; simp [hnd.1]
        · simp [hjc]
    rw [hfold (List.finRange n) (List.nodup_finRange n), if_pos (List.mem_finRange j)]
  rw [heqm]

lemma pbw_linearIndependent {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    LinearIndependent ℂ (pbwMon b) := by
  rw [linearIndependent_iff']
  intro s c hsum m hm
  have h1 := congrArg (fun u => (pbwAlgRep b u 1).coeff m) hsum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    pbwAlgRep_pbwMon_one, map_zero, LinearMap.zero_apply, MvPolynomial.coeff_zero,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
  simpa [hm] using h1

/-- The Poincare-Birkhoff-Witt basis of `U(L)` attached to an ordered basis `b` of `L`. -/
noncomputable def pbwBasis {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) :
    Module.Basis (Fin n →₀ ℕ) ℂ (UniversalEnvelopingAlgebra ℂ L) :=
  Module.Basis.mk (pbw_linearIndependent b) (pbw_span_eq_top b).ge

lemma pbwBasis_apply {L : Type u} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ L) (m : Fin n →₀ ℕ) :
    pbwBasis b m = pbwMon b m :=
  Module.Basis.mk_apply _ _ m

end PBW

/-! ## Section 2: Root system, rational dual Killing form, Weyl group, and adapted root vectors -/

section RootData

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
variable {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra]

/-- Dual Killing bilinear form on `h*`, `⟨λ, μ⟩_κ = λ((cartanEquivDual h).symm μ)`. -/
noncomputable def dualKilling (lam mu : Module.Dual ℂ h) : ℂ :=
  lam ((IsKilling.cartanEquivDual h).symm mu)

lemma dualKilling_eq_killing (lam mu : Module.Dual ℂ h) :
    dualKilling lam mu =
      killingForm ℂ g ((IsKilling.cartanEquivDual h).symm lam)
        ((IsKilling.cartanEquivDual h).symm mu) := by
  have h1 : IsKilling.cartanEquivDual h ((IsKilling.cartanEquivDual h).symm lam)
      ((IsKilling.cartanEquivDual h).symm mu) =
      lam ((IsKilling.cartanEquivDual h).symm mu) := by
    rw [LinearEquiv.apply_symm_apply]
  rw [dualKilling, ← h1, IsKilling.cartanEquivDual_apply_apply]
  rfl

lemma dualKilling_comm (lam mu : Module.Dual ℂ h) :
    dualKilling lam mu = dualKilling mu lam := by
  rw [dualKilling_eq_killing, dualKilling_eq_killing,
    LieModule.traceForm_comm ℂ g g]

lemma dualKilling_add_left (l₁ l₂ mu : Module.Dual ℂ h) :
    dualKilling (l₁ + l₂) mu = dualKilling l₁ mu + dualKilling l₂ mu := rfl

lemma dualKilling_sub_left (l₁ l₂ mu : Module.Dual ℂ h) :
    dualKilling (l₁ - l₂) mu = dualKilling l₁ mu - dualKilling l₂ mu := rfl

lemma dualKilling_smul_left (c : ℂ) (lam mu : Module.Dual ℂ h) :
    dualKilling (c • lam) mu = c * dualKilling lam mu := rfl

lemma dualKilling_add_right (lam m₁ m₂ : Module.Dual ℂ h) :
    dualKilling lam (m₁ + m₂) = dualKilling lam m₁ + dualKilling lam m₂ := by
  simp only [dualKilling, map_add]

lemma dualKilling_sub_right (lam m₁ m₂ : Module.Dual ℂ h) :
    dualKilling lam (m₁ - m₂) = dualKilling lam m₁ - dualKilling lam m₂ := by
  simp only [dualKilling, map_sub]

lemma dualKilling_smul_right (lam : Module.Dual ℂ h) (c : ℂ) (mu : Module.Dual ℂ h) :
    dualKilling lam (c • mu) = c * dualKilling lam mu := by
  simp only [dualKilling, map_smul, smul_eq_mul]

lemma dualKilling_sum_left {ι : Type*} (s : Finset ι) (f : ι → Module.Dual ℂ h)
    (mu : Module.Dual ℂ h) :
    dualKilling (∑ i ∈ s, f i) mu = ∑ i ∈ s, dualKilling (f i) mu := by
  simp only [dualKilling, LinearMap.sum_apply]

lemma dualKilling_sum_right {ι : Type*} (s : Finset ι) (lam : Module.Dual ℂ h)
    (f : ι → Module.Dual ℂ h) :
    dualKilling lam (∑ i ∈ s, f i) = ∑ i ∈ s, dualKilling lam (f i) := by
  simp only [dualKilling, map_sum]

lemma dualKilling_nondeg {l₁ l₂ : Module.Dual ℂ h}
    (h1 : ∀ mu : Module.Dual ℂ h, dualKilling l₁ mu = dualKilling l₂ mu) : l₁ = l₂ := by
  ext x
  have hx := h1 (IsKilling.cartanEquivDual h x)
  simpa [dualKilling] using hx

lemma root_dualKilling_self_rat_pos (α : h.root) :
    ∃ q : ℚ, 0 < q ∧ dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h) = (q : ℂ) := by
  have hα : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
  have hne : dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h) ≠ 0 :=
    IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα
  have hcor : killingForm ℂ g (IsKilling.coroot α.1 : g) (IsKilling.coroot α.1 : g) =
      ∑ β ∈ h.root, (β (IsKilling.coroot α.1)) ^ 2 := by
    have hr := LinearMap.congr_fun
      (LinearMap.congr_fun (IsKilling.restrict_killingForm_eq_sum (K := ℂ) (L := g) (H := h))
        (IsKilling.coroot α.1)) (IsKilling.coroot α.1)
    change killingForm ℂ g (IsKilling.coroot α.1 : g) (IsKilling.coroot α.1 : g) = _ at hr
    rw [hr]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, sq]
    rfl
  have hint : ∀ β ∈ h.root, ∃ z : ℤ, β (IsKilling.coroot α.1) = (z : ℂ) := fun β _ =>
    ⟨_, IsKilling.apply_coroot_eq_cast α.1 β⟩
  choose zf hzf using hint
  let S : ℤ := ∑ β ∈ h.root.attach, (zf β.1 β.2) ^ 2
  have hSpos : (0 : ℤ) < S := by
    have hmem : (⟨α.1, α.2⟩ : {β // β ∈ h.root}) ∈ h.root.attach := Finset.mem_attach _ _
    have hαz : zf α.1 α.2 = 2 := by
      have h2 : (zf α.1 α.2 : ℂ) = (2 : ℤ) := by
        rw [← hzf α.1 α.2, IsKilling.root_apply_coroot hα]; norm_num
      exact Int.cast_injective h2
    have hterm : (0 : ℤ) < (zf α.1 α.2) ^ 2 := by rw [hαz]; norm_num
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun b _ => sq_nonneg (zf b.1 b.2)) hmem)
  have hcorS : killingForm ℂ g (IsKilling.coroot α.1 : g) (IsKilling.coroot α.1 : g) = (S : ℂ) := by
    rw [hcor, ← Finset.sum_attach]
    simp only [S, Int.cast_sum, Int.cast_pow]
    exact Finset.sum_congr rfl fun b _ => by rw [hzf b.1 b.2]
  have hcor4 : killingForm ℂ g (IsKilling.coroot α.1 : g) (IsKilling.coroot α.1 : g) =
      4 * (dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h))⁻¹ := by
    have htr := IsKilling.traceForm_coroot α.1 (IsKilling.coroot α.1)
    rw [← LieAlgebra.restrict_killingForm] at htr
    change killingForm ℂ g (IsKilling.coroot α.1 : g) (IsKilling.coroot α.1 : g) = _ at htr
    rw [htr, IsKilling.root_apply_coroot hα]
    change 2 • ((dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h))⁻¹ • (2 : ℂ)) = _
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  refine ⟨4 / (S : ℚ), div_pos (by norm_num) (Int.cast_pos.mpr hSpos), ?_⟩
  have hS_ne : (S : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hSpos)
  have heq : (S : ℂ) = 4 * (dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h))⁻¹ :=
    hcorS.symm.trans hcor4
  push_cast
  rw [eq_div_iff hS_ne]
  have hm := congrArg (· * dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h)) heq
  simp only [mul_assoc, inv_mul_cancel₀ hne, mul_one] at hm
  rw [mul_comm, hm]

lemma apply_coroot_eq_dualKilling (lam : Module.Dual ℂ h) (α : h.root) :
    lam (IsKilling.coroot α.1) =
      2 * (dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h))⁻¹ *
        dualKilling lam (α.1 : Module.Dual ℂ h) := by
  unfold IsKilling.coroot dualKilling
  rw [map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul]
  norm_num; ring

lemma dualKilling_root_eq_apply_coroot (lam : Module.Dual ℂ h) (α : h.root) :
    dualKilling lam (α.1 : Module.Dual ℂ h) =
      (dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h) / 2) *
        lam (IsKilling.coroot α.1) := by
  have hne : dualKilling (α.1 : Module.Dual ℂ h) (α.1 : Module.Dual ℂ h) ≠ 0 :=
    IsKilling.root_apply_cartanEquivDual_symm_ne_zero (LieSubalgebra.isNonZero_coe_root α)
  rw [apply_coroot_eq_dualKilling]
  field_simp [hne]

/-- Fundamental weights `ω_i ∈ h*` dual to the simple coroot basis `B.toCoweightBasis`. -/
noncomputable def fundWt (B : (IsKilling.rootSystem h).Base) (i : B.support) :
    Module.Dual ℂ h :=
  letI : DecidableEq B.support := Classical.decEq _
  B.toCoweightBasis.dualBasis i

lemma fundWt_apply_coroot (B : (IsKilling.rootSystem h).Base)
    [DecidableEq B.support] (i j : B.support) :
    fundWt B i (IsKilling.coroot j.1.1) = if i = j then 1 else 0 := by
  have h2 : B.toCoweightBasis j = IsKilling.coroot j.1.1 := B.toCoweightBasis_apply j
  rw [← h2]
  have h1 : ∀ (d : DecidableEq B.support),
      ((letI : DecidableEq B.support := d; B.toCoweightBasis.dualBasis i) : Module.Dual ℂ h)
        (B.toCoweightBasis j) = if i = j then (1 : ℂ) else 0 := by
    intro d; let _ : DecidableEq B.support := d
    change B.toCoweightBasis.dualBasis i (B.toCoweightBasis j) = _
    rw [B.toCoweightBasis.dualBasis_apply_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact (h1 (Classical.decEq _)).trans (by by_cases hij : i = j <;> simp [hij])

lemma dual_eq_sum_fundWt (B : (IsKilling.rootSystem h).Base) (lam : Module.Dual ℂ h) :
    lam = ∑ i : B.support, lam (IsKilling.coroot i.1.1) • fundWt B i := by
  classical
  apply B.toCoweightBasis.ext
  intro j
  rw [B.toCoweightBasis_apply]
  simp [fundWt_apply_coroot]

lemma dualKilling_fundWt_simple (B : (IsKilling.rootSystem h).Base)
    [DecidableEq B.support] (i j : B.support) :
    dualKilling (fundWt B i) (j.1.1 : Module.Dual ℂ h) =
      if i = j then
        dualKilling (i.1.1 : Module.Dual ℂ h) (i.1.1 : Module.Dual ℂ h) / 2
      else 0 := by
  rw [dualKilling_root_eq_apply_coroot, fundWt_apply_coroot]
  split_ifs with hij
  · subst hij; ring
  · ring

lemma coroot_pos_eq_sum_nat (B : (IsKilling.rootSystem h).Base) {α : h.root} (hα : B.IsPos α) :
    ∃ c : B.support → ℕ,
      IsKilling.coroot α.1 = ∑ j : B.support, (c j : ℂ) • IsKilling.coroot j.1.1 := by
  classical
  rcases B.exists_root_eq_sum_nat_or_neg α with ⟨a, _, ha | ha⟩
  · have hαeq : (α.1 : Module.Dual ℂ h) =
        ∑ j : B.support, (a j.1 : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
      have h1 : (IsKilling.rootSystem h).root α = ∑ j ∈ B.support, a j • (j.1 : Module.Dual ℂ h) :=
        ha
      rw [← Finset.sum_attach (s := B.support)] at h1
      simpa [Nat.cast_smul_eq_nsmul] using h1
    rcases B.flip.exists_root_eq_sum_nat_or_neg α with ⟨c, _, hc | hc⟩
    · refine ⟨fun j => c j.1, ?_⟩
      change (IsKilling.rootSystem h).coroot α = _
      have h1 : (IsKilling.rootSystem h).coroot α =
          ∑ j ∈ B.support, c j • IsKilling.coroot j.1 := hc
      rw [← Finset.sum_attach (s := B.support)] at h1
      simpa [Nat.cast_smul_eq_nsmul] using h1
    · exfalso
      have hceq : IsKilling.coroot α.1 =
          -(∑ j : B.support, (c j.1 : ℂ) • IsKilling.coroot j.1.1) := by
        have h1 : (IsKilling.rootSystem h).coroot α =
            -(∑ j ∈ B.support, c j • IsKilling.coroot j.1) := hc
        rw [← Finset.sum_attach (s := B.support)] at h1
        simpa [Nat.cast_smul_eq_nsmul] using h1
      rcases root_dualKilling_self_rat_pos α with ⟨qα, hqα_pos, hqα⟩
      have hcoeff : ∀ j : B.support,
          -(c j.1 : ℂ) = (a j.1 : ℂ) *
            (dualKilling (j.1.1 : Module.Dual ℂ h) (j.1.1 : Module.Dual ℂ h) / (qα : ℂ)) := by
        intro j
        have hlhs : fundWt B j (IsKilling.coroot α.1) = -(c j.1 : ℂ) := by
          simp [hceq, fundWt_apply_coroot]
        have hrhs : fundWt B j (IsKilling.coroot α.1) =
            (a j.1 : ℂ) *
              (dualKilling (j.1.1 : Module.Dual ℂ h) (j.1.1 : Module.Dual ℂ h) / (qα : ℂ)) := by
          rw [apply_coroot_eq_dualKilling, hqα, hαeq, dualKilling_sum_right]
          simp only [dualKilling_smul_right, dualKilling_fundWt_simple, mul_ite, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
          have hqne : (qα : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_gt hqα_pos)
          field_simp [hqne]
        exact hlhs.symm.trans hrhs
      have hall0 : ∀ j : B.support, a j.1 = 0 := by
        intro j
        rcases root_dualKilling_self_rat_pos j.1 with ⟨qj, hqj_pos, hqj⟩
        have hcj := hcoeff j
        rw [hqj] at hcj
        have hrat : -(c j.1 : ℚ) = (a j.1 : ℚ) * (qj / qα) := by
          exact_mod_cast hcj
        have hnn : (0 : ℚ) ≤ (a j.1 : ℚ) * (qj / qα) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg hqj_pos.le hqα_pos.le)
        have hnp : (a j.1 : ℚ) * (qj / qα) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℚ) (c j.1)]
        have hz : (a j.1 : ℚ) * (qj / qα) = 0 := le_antisymm hnp hnn
        have hqdiv : qj / qα ≠ 0 := ne_of_gt (div_pos hqj_pos hqα_pos)
        exact_mod_cast (mul_eq_zero.mp hz).resolve_right hqdiv
      have hα0 : (α.1 : Module.Dual ℂ h) = 0 := by
        rw [hαeq]; exact Finset.sum_eq_zero fun j _ => by simp [hall0 j]
      exact (IsKilling.rootSystem h).ne_zero α hα0
  · exfalso
    have hht : B.height α ≤ 0 := by
      have heq : (IsKilling.rootSystem h).root α =
          ∑ j ∈ B.support, (-(a j : ℤ)) • (IsKilling.rootSystem h).root j := by
        rw [ha, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp
      rw [B.height_eq_sum heq]
      exact Finset.sum_nonpos fun j _ => by omega
    exact not_lt_of_ge hht hα

lemma isDominantIntegral_iff_support (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (lam : Module.Dual ℂ h) :
    IsDominantIntegral g h Ψ lam ↔
      ∀ i : B.support, ∃ n : ℕ, lam (IsKilling.coroot i.1.1) = (n : ℂ) := by
  constructor
  · intro hdom i
    exact hdom i.1 (by rw [hΨ]; exact B.isPos_of_mem_support i.2)
  · intro hsup α hα
    have hpos : B.IsPos α := by rwa [hΨ] at hα
    rcases coroot_pos_eq_sum_nat B hpos with ⟨c, hc⟩
    choose nf hnf using hsup
    refine ⟨∑ j : B.support, c j * nf j, ?_⟩
    rw [hc, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hnf j, Nat.cast_mul]

lemma fundWt_isDominantIntegral (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (i : B.support) :
    IsDominantIntegral g h Ψ (fundWt B i) := by
  classical
  rw [isDominantIntegral_iff_support B hΨ]
  intro j
  by_cases hij : i = j
  · exact ⟨1, by simp [fundWt_apply_coroot, hij]⟩
  · exact ⟨0, by simp [fundWt_apply_coroot, hij]⟩

lemma halfSumPosRoots_apply_coroot (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (j : B.support) :
    halfSumPosRoots g h Ψ (IsKilling.coroot j.1.1) = 1 := by
  classical
  let P := IsKilling.rootSystem h
  let posF : Finset h.root := Finset.univ.filter (fun α : h.root => α ∈ Ψ)
  have hmem_j : j.1 ∈ posF := by
    simp [posF, hΨ, B.isPos_of_mem_support j.2]
  let S : Finset h.root := posF.erase j.1
  let σ := P.reflectionPerm j.1
  have hσ_mem : ∀ α ∈ S, σ α ∈ S := by
    intro α hα
    have hne : α ≠ j.1 := (Finset.mem_erase.mp hα).1
    have hpos : B.IsPos α := by
      have : α ∈ posF := (Finset.mem_erase.mp hα).2
      simpa [posF, hΨ] using this
    have hσpos : B.IsPos (σ α) := hpos.reflectionPerm j.2 hne
    have hσne : σ α ≠ j.1 := by
      intro heq
      have h1 : α = σ j.1 := by
        have := congrArg σ heq
        simpa [σ] using this
      have hht : B.height α = -1 := by
        have hself : B.height (σ j.1) = -B.height j.1 := by
          have hs : P.root (σ j.1) =
              ∑ k ∈ B.support, (if k = j.1 then (-1 : ℤ) else 0) • P.root k := by
            rw [P.root_reflectionPerm, P.reflection_apply_self]
            simp only [ite_smul, neg_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos j.2]
          rw [B.height_eq_sum hs, Finset.sum_ite_eq', if_pos j.2,
            B.height_one_of_mem_support j.2]
        rw [h1, hself, B.height_one_of_mem_support j.2]
      have : 0 < B.height α := hpos
      omega
    refine Finset.mem_erase.mpr ⟨hσne, ?_⟩
    simp [posF, hΨ, hσpos]
  have hσ_apply : ∀ α : h.root,
      ((σ α).1 : Module.Dual ℂ h) (IsKilling.coroot j.1.1) =
        -(α.1 (IsKilling.coroot j.1.1)) := by
    intro α
    have h1 : P.root (σ α) = P.reflection j.1 (P.root α) := P.root_reflectionPerm j.1 α
    have h2 := congrArg (fun f : Module.Dual ℂ h => f (IsKilling.coroot j.1.1)) h1
    change (σ α).1 (IsKilling.coroot j.1.1) =
      α.1 (IsKilling.coroot j.1.1) -
        α.1 (IsKilling.coroot j.1.1) * j.1.1 (IsKilling.coroot j.1.1) at h2
    rw [IsKilling.root_apply_coroot (LieSubalgebra.isNonZero_coe_root j.1)] at h2
    change (σ α).1 (IsKilling.coroot j.1.1) = _
    linear_combination h2
  have hsumS : ∑ α ∈ S, α.1 (IsKilling.coroot j.1.1) = 0 := by
    have hbij : ∑ α ∈ S, α.1 (IsKilling.coroot j.1.1) =
        ∑ α ∈ S, (σ α).1 (IsKilling.coroot j.1.1) :=
      (Finset.sum_bij (fun α _ => σ α) hσ_mem
        (fun _ _ _ _ h => σ.injective h)
        (fun α hα => ⟨σ α, hσ_mem α hα, by simp [σ]⟩)
        (fun _ _ => rfl)).symm
    have hneg : ∑ α ∈ S, (σ α).1 (IsKilling.coroot j.1.1) =
        -(∑ α ∈ S, α.1 (IsKilling.coroot j.1.1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ => hσ_apply α
    have h2 : ∑ α ∈ S, α.1 (IsKilling.coroot j.1.1) =
        -(∑ α ∈ S, α.1 (IsKilling.coroot j.1.1)) := hbij.trans hneg
    linear_combination h2 / 2
  have hsumPos : ∑ α ∈ posF, α.1 (IsKilling.coroot j.1.1) = 2 := by
    rw [← Finset.add_sum_erase _ _ hmem_j, hsumS, add_zero,
      IsKilling.root_apply_coroot (LieSubalgebra.isNonZero_coe_root j.1)]
  have hfilt : @Finset.filter h.root (fun α => α ∈ Ψ) (Classical.decPred _) Finset.univ = posF := by
    ext α; simp [posF]
  unfold halfSumPosRoots
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Weight.toLinear_apply, smul_eq_mul]
  rw [hfilt, hsumPos]
  norm_num

lemma dualKilling_fundWt_rat (B : (IsKilling.rootSystem h).Base) (i j : B.support) :
    ∃ q : ℚ, dualKilling (fundWt B i) (fundWt B j) = (q : ℂ) := by
  classical
  have hint : ∀ a b : B.support, ∃ z : ℤ, b.1.1 (IsKilling.coroot a.1.1) = (z : ℂ) := fun a b =>
    ⟨_, IsKilling.apply_coroot_eq_cast a.1.1 b.1.1⟩
  choose C hC using hint
  let Cq : Matrix B.support B.support ℚ := fun a b => (C a b : ℚ)
  let Cc : Matrix B.support B.support ℂ := Cq.map (algebraMap ℚ ℂ)
  have hCc_entry : ∀ a b : B.support, Cc a b = b.1.1 (IsKilling.coroot a.1.1) := by
    intro a b; rw [hC a b]; change ((C a b : ℚ) : ℂ) = (C a b : ℂ); exact Rat.cast_intCast _
  have hroot_exp : ∀ b : B.support,
      (b.1.1 : Module.Dual ℂ h) = ∑ a : B.support, Cc a b • fundWt B a := by
    intro b
    conv_lhs => rw [dual_eq_sum_fundWt B (b.1.1 : Module.Dual ℂ h)]
    exact Finset.sum_congr rfl fun a _ => by rw [hCc_entry]; rfl
  have hdet_ne : Cq.det ≠ 0 := by
    intro h0
    have hCc_det : Cc.det = 0 := by
      have hmd := RingHom.map_det (algebraMap ℚ ℂ) Cq
      have hmeq : (RingHom.mapMatrix (algebraMap ℚ ℂ)) Cq = Cc := rfl
      rw [hmeq, h0, map_zero] at hmd
      exact hmd.symm
    have hnu : ¬ IsUnit Cc := fun hu =>
      (Matrix.isUnit_iff_isUnit_det Cc).mp hu |>.ne_zero hCc_det
    have hker : ∃ v : B.support → ℂ, v ≠ 0 ∧ Cc.mulVec v = 0 := by
      by_contra! hall
      have hinj : Function.Injective Cc.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro v hv; by_contra hne; exact hall v hne hv
      have hbij : Function.Bijective Cc.mulVecLin :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let e := LinearEquiv.ofBijective Cc.mulVecLin hbij
      let Minv := LinearMap.toMatrix (Pi.basisFun ℂ B.support) (Pi.basisFun ℂ B.support)
        e.symm.toLinearMap
      have hmul : Cc * Minv = 1 := by
        apply Matrix.ext; intro a b
        have hap : Cc.mulVec (e.symm (Pi.single b 1)) = Pi.single b 1 :=
          e.apply_symm_apply (Pi.single b 1)
        have ha := congrFun hap a
        have hmv : (Cc * Minv) a b = Cc.mulVec (e.symm (Pi.single b 1)) a := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Minv,
            LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
          rfl
        rw [hmv, ha, Matrix.one_apply, Pi.single_apply]
      exact hnu (Matrix.isUnit_det_of_right_inverse hmul |> (Matrix.isUnit_iff_isUnit_det Cc).mpr)
    rcases hker with ⟨v, hv_ne, hv0⟩
    have hsum0 : ∑ b : B.support, v b • B.toWeightBasis b = 0 := by
      have h1 : ∑ b : B.support, v b • (b.1.1 : Module.Dual ℂ h) = 0 := by
        simp_rw [hroot_exp, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_smul]
        have ha : ∑ b : B.support, v b * Cc a b = 0 := by
          have := congrFun hv0 a
          simpa [Matrix.mulVec, dotProduct, mul_comm] using this
        rw [ha, zero_smul]
      simpa [B.toWeightBasis_apply] using h1
    have hall0 : ∀ b : B.support, v b = 0 :=
      Fintype.linearIndependent_iff.mp B.toWeightBasis.linearIndependent v hsum0
    exact hv_ne (funext hall0)
  have hunit : IsUnit Cq.det := isUnit_iff_ne_zero.mpr hdet_ne
  let Dq : Matrix B.support B.support ℚ := Cq⁻¹
  have hmul_q : Cq * Dq = 1 := Matrix.mul_nonsing_inv Cq hunit
  have hfund_exp : fundWt B j = ∑ b : B.support, (Dq b j : ℂ) • (b.1.1 : Module.Dual ℂ h) := by
    simp_rw [hroot_exp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff : ∀ a : B.support,
        ∑ b : B.support, (Dq b j : ℂ) * Cc a b = if a = j then 1 else 0 := by
      intro a
      have haj : (Cq * Dq) a j = (1 : Matrix B.support B.support ℚ) a j := by rw [hmul_q]
      simp only [Matrix.mul_apply, Matrix.one_apply] at haj
      have hajC : ∑ b : B.support, (Cq a b : ℂ) * (Dq b j : ℂ) = if a = j then 1 else 0 := by
        by_cases h : a = j
        · subst h; simp only [if_true] at haj ⊢; exact_mod_cast haj
        · simp only [if_neg h] at haj ⊢; exact_mod_cast haj
      rw [← hajC]
      exact Finset.sum_congr rfl fun b _ => by
        change (Dq b j : ℂ) * (Cq a b : ℂ) = (Cq a b : ℂ) * (Dq b j : ℂ); ring
    have hsum : ∑ a : B.support, (∑ b : B.support, (Dq b j : ℂ) * Cc a b) • fundWt B a =
        fundWt B j := by
      simp only [hcoeff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_smul
  rcases root_dualKilling_self_rat_pos i.1 with ⟨qi, _, hqi⟩
  refine ⟨Dq i j * (qi / 2), ?_⟩
  rw [hfund_exp, dualKilling_sum_right]
  simp only [dualKilling_smul_right, dualKilling_fundWt_simple, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hqi]
  push_cast
  rfl

/-- Simple reflection `s_i ∈ GL(h*)` attached to `i : B.support`. -/
noncomputable def simpleRefl (B : (IsKilling.rootSystem h).Base) (i : B.support) :
    Module.Dual ℂ h ≃ₗ[ℂ] Module.Dual ℂ h :=
  (IsKilling.rootSystem h).reflection i.1

lemma simpleRefl_apply (B : (IsKilling.rootSystem h).Base) (i : B.support)
    (lam : Module.Dual ℂ h) :
    simpleRefl B i lam = lam - lam (IsKilling.coroot i.1.1) • (i.1.1 : Module.Dual ℂ h) :=
  rfl

lemma simpleRefl_self_apply (B : (IsKilling.rootSystem h).Base) (i : B.support)
    (lam : Module.Dual ℂ h) :
    simpleRefl B i (simpleRefl B i lam) = lam := by
  ext x
  simp only [simpleRefl_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Weight.toLinear_apply, smul_eq_mul,
    IsKilling.root_apply_coroot (LieSubalgebra.isNonZero_coe_root i.1)]
  ring

lemma simpleRefl_symm (B : (IsKilling.rootSystem h).Base) (i : B.support) :
    (simpleRefl B i).symm = simpleRefl B i := by
  apply LinearEquiv.ext; intro lam
  apply (simpleRefl B i).injective
  rw [LinearEquiv.apply_symm_apply, simpleRefl_self_apply]

/-- The Weyl group `W ≤ GL(h*)` generated by the simple reflections `s_i` (`i ∈ B.support`). -/
noncomputable def weylGroup (B : (IsKilling.rootSystem h).Base) :
    Subgroup (Module.Dual ℂ h ≃ₗ[ℂ] Module.Dual ℂ h) :=
  Subgroup.closure (Set.range (simpleRefl B))

lemma simpleRefl_mem_weylGroup (B : (IsKilling.rootSystem h).Base) (i : B.support) :
    simpleRefl B i ∈ weylGroup B :=
  Subgroup.subset_closure ⟨i, rfl⟩

lemma weylGroup_maps_root (B : (IsKilling.rootSystem h).Base)
    (w : weylGroup B) (α : h.root) :
    ∃ β : h.root, w.1 (α.1 : Module.Dual ℂ h) = (β.1 : Module.Dual ℂ h) := by
  refine Subgroup.closure_induction
    ?_ ?_ ?_ ?_ w.2 α
  · rintro _ ⟨i, rfl⟩ α
    exact ⟨(IsKilling.rootSystem h).reflectionPerm i.1 α,
      ((IsKilling.rootSystem h).root_reflectionPerm i.1 α).symm⟩
  · intro α; exact ⟨α, rfl⟩
  · intro u v _ _ hu hv α
    rcases hv α with ⟨β, hβ⟩
    rcases hu β with ⟨γ, hγ⟩
    exact ⟨γ, by change u (v (α.1 : Module.Dual ℂ h)) = _; rw [hβ, hγ]⟩
  · intro u hu _ α
    have hpair : ∀ v ∈ weylGroup B,
        (∀ γ : h.root, ∃ β : h.root, v (γ.1 : Module.Dual ℂ h) = (β.1 : Module.Dual ℂ h)) ∧
        (∀ γ : h.root, ∃ β : h.root, v⁻¹ (γ.1 : Module.Dual ℂ h) = (β.1 : Module.Dual ℂ h)) :=
      fun v hv => Subgroup.closure_induction
        (fun _ hmem => by
          rcases hmem with ⟨i, rfl⟩
          exact ⟨fun γ => ⟨(IsKilling.rootSystem h).reflectionPerm i.1 γ,
              ((IsKilling.rootSystem h).root_reflectionPerm i.1 γ).symm⟩,
            fun γ => by
              rw [show (simpleRefl B i)⁻¹ = simpleRefl B i from simpleRefl_symm B i]
              exact ⟨(IsKilling.rootSystem h).reflectionPerm i.1 γ,
                ((IsKilling.rootSystem h).root_reflectionPerm i.1 γ).symm⟩⟩)
        ⟨fun γ => ⟨γ, rfl⟩, fun γ => ⟨γ, rfl⟩⟩
        (fun u₁ u₂ _ _ h₁ h₂ => ⟨fun γ => by
            rcases h₂.1 γ with ⟨β, hβ⟩; rcases h₁.1 β with ⟨δ, hδ⟩
            exact ⟨δ, by change u₁ (u₂ _) = _; rw [hβ, hδ]⟩,
          fun γ => by
            rw [mul_inv_rev]
            rcases h₁.2 γ with ⟨β, hβ⟩; rcases h₂.2 β with ⟨δ, hδ⟩
            exact ⟨δ, by change u₂⁻¹ (u₁⁻¹ _) = _; rw [hβ, hδ]⟩⟩)
        (fun _ _ hv₁ => ⟨hv₁.2, fun γ => by rw [inv_inv]; exact hv₁.1 γ⟩) hv
    exact (hpair u hu).2 α

lemma weylGroup_finite (B : (IsKilling.rootSystem h).Base) : Finite (weylGroup B) := by
  let f : weylGroup B → (h.root → h.root) := fun w α =>
    Classical.choose (weylGroup_maps_root B w α)
  have hf : Function.Injective f := by
    intro w₁ w₂ heq
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply B.toWeightBasis.ext
    intro i
    have hi : f w₁ i.1 = f w₂ i.1 := congrFun heq i.1
    have h1 : w₁.1 (i.1.1 : Module.Dual ℂ h) = ((f w₁ i.1).1 : Module.Dual ℂ h) :=
      Classical.choose_spec (weylGroup_maps_root B w₁ i.1)
    have h2 : w₂.1 (i.1.1 : Module.Dual ℂ h) = ((f w₂ i.1).1 : Module.Dual ℂ h) :=
      Classical.choose_spec (weylGroup_maps_root B w₂ i.1)
    rw [B.toWeightBasis_apply]
    change w₁.1 (i.1.1 : Module.Dual ℂ h) = w₂.1 (i.1.1 : Module.Dual ℂ h)
    rw [h1, h2, hi]
  exact Finite.of_injective f hf

lemma dualKilling_weylGroup (B : (IsKilling.rootSystem h).Base) (w : weylGroup B)
    (lam mu : Module.Dual ℂ h) :
    dualKilling (w.1 lam) (w.1 mu) = dualKilling lam mu := by
  have hrefl : ∀ (i : B.support) (l m : Module.Dual ℂ h),
      dualKilling (simpleRefl B i l) m = dualKilling l (simpleRefl B i m) := by
    intro i l m
    have hne : dualKilling (i.1.1 : Module.Dual ℂ h) (i.1.1 : Module.Dual ℂ h) ≠ 0 :=
      IsKilling.root_apply_cartanEquivDual_symm_ne_zero (LieSubalgebra.isNonZero_coe_root i.1)
    simp only [simpleRefl_apply, dualKilling_sub_left, dualKilling_sub_right,
      dualKilling_smul_left, dualKilling_smul_right, apply_coroot_eq_dualKilling]
    rw [dualKilling_comm (i.1.1 : Module.Dual ℂ h) m,
      dualKilling_comm l (i.1.1 : Module.Dual ℂ h)]
    ring
  refine Subgroup.closure_induction
    ?_ (fun _ _ => rfl)
    (fun u v _ _ hu hv l m => (hu (v l) (v m)).trans (hv l m))
    (fun u _ hu l m => by
      have := hu (u⁻¹ l) (u⁻¹ m)
      simpa using this.symm)
    w.2 lam mu
  rintro _ ⟨i, rfl⟩ l m
  rw [hrefl i l (simpleRefl B i m), simpleRefl_self_apply]

/-- A weight `ν ∈ h*` is integral if `ν(α_i∨) ∈ ℤ` for every simple root `α_i ∈ B.support`. -/
def IsIntegralWt (B : (IsKilling.rootSystem h).Base) (nu : Module.Dual ℂ h) : Prop :=
  ∀ i : B.support, ∃ z : ℤ, nu (IsKilling.coroot i.1.1) = (z : ℂ)

lemma isIntegralWt_of_dom (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) {lam : Module.Dual ℂ h}
    (hlam : IsDominantIntegral g h Ψ lam) : IsIntegralWt B lam := by
  intro i
  rcases (isDominantIntegral_iff_support B hΨ lam).mp hlam i with ⟨n, hn⟩
  exact ⟨(n : ℤ), by simpa using hn⟩

lemma isIntegralWt_root (B : (IsKilling.rootSystem h).Base) (α : h.root) :
    IsIntegralWt B (α.1 : Module.Dual ℂ h) := fun i =>
  ⟨_, IsKilling.apply_coroot_eq_cast i.1.1 α.1⟩

lemma isIntegralWt_sub (B : (IsKilling.rootSystem h).Base) {l₁ l₂ : Module.Dual ℂ h}
    (h₁ : IsIntegralWt B l₁) (h₂ : IsIntegralWt B l₂) : IsIntegralWt B (l₁ - l₂) := by
  intro i
  rcases h₁ i with ⟨z₁, hz₁⟩
  rcases h₂ i with ⟨z₂, hz₂⟩
  exact ⟨z₁ - z₂, by simp [hz₁, hz₂]⟩

lemma isIntegralWt_weyl (B : (IsKilling.rootSystem h).Base) (w : weylGroup B)
    {nu : Module.Dual ℂ h} (hnu : IsIntegralWt B nu) : IsIntegralWt B (w.1 nu) := by
  have hstep : ∀ (i : B.support) {l : Module.Dual ℂ h},
      IsIntegralWt B l → IsIntegralWt B (simpleRefl B i l) := by
    intro i l hl j
    rcases hl i with ⟨zi, hzi⟩
    rcases hl j with ⟨zj, hzj⟩
    rcases isIntegralWt_root B i.1 j with ⟨zij, hzij⟩
    exact ⟨zj - zi * zij, by simp [simpleRefl_apply, hzi, hzj, hzij]⟩
  have hcl : ∀ u ∈ weylGroup B,
      (∀ l, IsIntegralWt B l → IsIntegralWt B (u l)) ∧
      (∀ l, IsIntegralWt B l → IsIntegralWt B (u⁻¹ l)) := fun u hu =>
    Subgroup.closure_induction
      (fun _ hv => by
        rcases hv with ⟨i, rfl⟩
        exact ⟨fun _ hl => hstep i hl, fun _ hl => by
        rw [show (simpleRefl B i)⁻¹ = simpleRefl B i from simpleRefl_symm B i]
        exact hstep i hl⟩)
      ⟨fun _ hl => hl, fun _ hl => hl⟩
      (fun _ _ _ _ hu hv => ⟨fun l hl => hu.1 _ (hv.1 l hl),
        fun l hl => by rw [mul_inv_rev]; exact hv.2 _ (hu.2 l hl)⟩)
      (fun _ _ hu => ⟨hu.2, fun l hl => by rw [inv_inv]; exact hu.1 l hl⟩) hu
  exact (hcl w.1 w.2).1 nu hnu

lemma dualKilling_integral_fundWt_rat (B : (IsKilling.rootSystem h).Base)
    {nu : Module.Dual ℂ h} (hnu : IsIntegralWt B nu) (i : B.support) :
    ∃ q : ℚ, dualKilling nu (fundWt B i) = (q : ℂ) := by
  choose zf hzf using hnu
  choose qf hqf using fun j => dualKilling_fundWt_rat B j i
  refine ⟨∑ j : B.support, (zf j : ℚ) * qf j, ?_⟩
  conv_lhs => rw [dual_eq_sum_fundWt B nu]
  rw [dualKilling_sum_left]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualKilling_smul_left, hzf j, hqf j]

/-- Dominance relation `ν ≤ μ`: `μ - ν` is an `ℕ`-linear combination of simple roots. -/
def domLe (B : (IsKilling.rootSystem h).Base) (nu mu : Module.Dual ℂ h) : Prop :=
  ∃ c : B.support → ℕ,
    mu - nu = ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h)

lemma domLe_refl (B : (IsKilling.rootSystem h).Base) (mu : Module.Dual ℂ h) :
    domLe B mu mu :=
  ⟨0, by simp⟩

lemma domLe_trans (B : (IsKilling.rootSystem h).Base) {l₁ l₂ l₃ : Module.Dual ℂ h}
    (h₁ : domLe B l₁ l₂) (h₂ : domLe B l₂ l₃) : domLe B l₁ l₃ := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  refine ⟨fun j => c₁ j + c₂ j, ?_⟩
  have hsub : l₃ - l₁ = (l₂ - l₁) + (l₃ - l₂) := by abel
  rw [hsub, hc₁, hc₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add, add_smul]

lemma domLe_antisymm (B : (IsKilling.rootSystem h).Base) {l₁ l₂ : Module.Dual ℂ h}
    (h₁ : domLe B l₁ l₂) (h₂ : domLe B l₂ l₁) : l₁ = l₂ := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  have hsum : ∑ j : B.support, ((c₁ j + c₂ j : ℕ) : ℂ) • B.toWeightBasis j = 0 := by
    have h0 : (l₂ - l₁) + (l₁ - l₂) = 0 := by abel
    rw [hc₁, hc₂, ← Finset.sum_add_distrib] at h0
    simpa [B.toWeightBasis_apply, Nat.cast_add, add_smul] using h0
  have hall := Fintype.linearIndependent_iff.mp B.toWeightBasis.linearIndependent _ hsum
  have hc10 : ∀ j : B.support, c₁ j = 0 := by
    intro j
    have hj : (c₁ j + c₂ j : ℕ) = 0 := Nat.cast_eq_zero.mp (hall j)
    omega
  have hsub0 : l₂ - l₁ = 0 := by
    rw [hc₁]; exact Finset.sum_eq_zero fun j _ => by simp [hc10 j]
  exact (sub_eq_zero.mp hsub0).symm

/-- When `domLe B ν μ`, the unique height `∑ j, c j ∈ ℕ` of `μ - ν`. -/
noncomputable def domHeight (B : (IsKilling.rootSystem h).Base) {nu mu : Module.Dual ℂ h}
    (hle : domLe B nu mu) : ℕ :=
  ∑ j : B.support, Classical.choose hle j

lemma domHeight_eq_of_sum (B : (IsKilling.rootSystem h).Base) {nu mu : Module.Dual ℂ h}
    (hle : domLe B nu mu) (c : B.support → ℕ)
    (hc : mu - nu = ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h)) :
    domHeight B hle = ∑ j : B.support, c j := by
  have hspec := Classical.choose_spec hle
  have heq : ∀ j : B.support, Classical.choose hle j = c j := by
    have h0 : ∑ j : B.support,
        ((Classical.choose hle j : ℂ) - (c j : ℂ)) • B.toWeightBasis j = 0 := by
      have hs : (∑ j : B.support, (Classical.choose hle j : ℂ) • (j.1.1 : Module.Dual ℂ h)) -
          (∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h)) = 0 := by
        rw [← hspec, ← hc, sub_self]
      rw [← Finset.sum_sub_distrib] at hs
      simpa [B.toWeightBasis_apply, sub_smul] using hs
    have hall := Fintype.linearIndependent_iff.mp B.toWeightBasis.linearIndependent _ h0
    intro j
    exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp (hall j))
  exact Finset.sum_congr rfl fun j _ => heq j

lemma dom_below_finite (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (mu : Module.Dual ℂ h)
    (hmu : IsDominantIntegral g h Ψ mu) :
    {nu : Module.Dual ℂ h | IsDominantIntegral g h Ψ nu ∧ domLe B nu mu}.Finite := by
  classical
  let rho2 : Module.Dual ℂ h := 2 • halfSumPosRoots g h Ψ
  have hrho2_eq : rho2 =
      ∑ α ∈ Finset.univ.filter (fun α : h.root => B.IsPos α), (α.1 : Module.Dual ℂ h) := by
    have hfilt : @Finset.filter h.root (fun α => α ∈ Ψ) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun α : h.root => B.IsPos α) := by
      ext α; simp [hΨ]
    ext x
    have h1 : rho2 x = (2 : ℂ) * halfSumPosRoots g h Ψ x := by
      simp only [rho2, two_smul, LinearMap.add_apply]; ring
    rw [h1]
    unfold halfSumPosRoots
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Weight.toLinear_apply, smul_eq_mul]
    rw [hfilt, ← mul_assoc]
    norm_num
  have hrho_root : ∀ j : B.support,
      ∃ q : ℚ, 0 < q ∧ dualKilling (j.1.1 : Module.Dual ℂ h) rho2 = (q : ℂ) := by
    intro j
    rcases root_dualKilling_self_rat_pos j.1 with ⟨qj, hqj_pos, hqj⟩
    refine ⟨qj, hqj_pos, ?_⟩
    rw [dualKilling_comm, dualKilling_root_eq_apply_coroot, hqj]
    have h2 : rho2 (IsKilling.coroot j.1.1) = 2 := by
      change 2 • halfSumPosRoots g h Ψ (IsKilling.coroot j.1.1) = 2
      rw [halfSumPosRoots_apply_coroot B hΨ j]; norm_num
    rw [h2]; ring
  choose qr hqr_pos hqr_eq using hrho_root
  have hdom_rho : ∀ {nu : Module.Dual ℂ h}, IsDominantIntegral g h Ψ nu →
      ∃ q : ℚ, 0 ≤ q ∧ dualKilling nu rho2 = (q : ℂ) := by
    intro nu hnu
    let posF := Finset.univ.filter (fun α : h.root => B.IsPos α)
    choose qα hqα_pos hqα using fun α : h.root => root_dualKilling_self_rat_pos α
    have hna : ∀ α : posF, ∃ n : ℕ, nu (IsKilling.coroot α.1.1) = (n : ℂ) := fun α =>
      hnu α.1 (by rw [hΨ]; exact (Finset.mem_filter.mp α.2).2)
    choose nα hnα using hna
    refine ⟨∑ α : posF, (qα α.1 / 2) * (nα α : ℚ),
      Finset.sum_nonneg fun α _ =>
        mul_nonneg (div_nonneg (hqα_pos α.1).le (by norm_num)) (Nat.cast_nonneg _), ?_⟩
    rw [hrho2_eq, dualKilling_sum_right, ← Finset.sum_attach (s := posF)]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [dualKilling_root_eq_apply_coroot, hqα α.1, hnα α]
  rcases hdom_rho hmu with ⟨qmu, hqmu_nn, hqmu_eq⟩
  choose bound hbound using fun j : B.support => exists_nat_ge (qmu / qr j)
  let box : Set (B.support → ℕ) := Set.pi Set.univ (fun j => Set.Iic (bound j))
  have hbox_fin : box.Finite := Set.Finite.pi fun j => Set.finite_Iic (bound j)
  refine (hbox_fin.image (fun c : B.support → ℕ =>
    mu - ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h))).subset ?_
  rintro nu ⟨hnu, c, hc⟩
  refine ⟨c, ?_, by show mu - ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h) = nu; rw [← hc]; abel⟩
  intro j _
  rcases hdom_rho hnu with ⟨qnu, hqnu_nn, hqnu_eq⟩
  have hsumC : (∑ i : B.support, (c i : ℚ) * qr i : ℂ) = (qmu - qnu : ℚ) := by
    have h1 : dualKilling (mu - nu) rho2 =
        ∑ i : B.support, dualKilling ((c i : ℂ) • (i.1.1 : Module.Dual ℂ h)) rho2 := by
      rw [← dualKilling_sum_left, ← hc]
    rw [dualKilling_sub_left, hqmu_eq, hqnu_eq] at h1
    have h1' : (qmu : ℂ) - (qnu : ℂ) = ∑ i : B.support, (c i : ℂ) * (qr i : ℂ) :=
      h1.trans (Finset.sum_congr rfl fun i _ => by rw [dualKilling_smul_left, hqr_eq i])
    push_cast; exact h1'.symm
  have hsumQ : ∑ i : B.support, (c i : ℚ) * qr i = qmu - qnu := by exact_mod_cast hsumC
  have hleQ : (c j : ℚ) * qr j ≤ qmu := by
    have h1 : (c j : ℚ) * qr j ≤ ∑ i : B.support, (c i : ℚ) * qr i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hqr_pos i).le)
        (Finset.mem_univ j)
    linarith
  have hcj : (c j : ℚ) ≤ (bound j : ℚ) :=
    ((le_div_iff₀ (hqr_pos j)).mpr hleQ).trans (hbound j)
  exact_mod_cast hcj

lemma posRoot_add_simple_lie (α₁ α₂ α₃ : h.root)
    (hadd : (α₃.1 : Module.Dual ℂ h) = (α₁.1 : Module.Dual ℂ h) + (α₂.1 : Module.Dual ℂ h))
    {h₂ e₂ f₂ : g} (ht : IsSl2Triple h₂ e₂ f₂)
    (he₂ : e₂ ∈ genWeightSpace g (α₂.1 : h → ℂ))
    (hf₂ : f₂ ∈ genWeightSpace g (-(α₂.1 : h → ℂ))) :
    ∃ x ∈ genWeightSpace g (α₁.1 : h → ℂ), ⁅e₂, x⁆ ≠ 0 ∧
      genWeightSpace g (α₃.1 : h → ℂ) ≤ (Submodule.span ℂ {⁅e₂, x⁆} : Submodule ℂ g) := by
  have hα₁ : α₁.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α₁
  have hα₂ : α₂.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α₂
  have hα₃ : α₃.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α₃
  have hh₂ : h₂ = (IsKilling.coroot α₂.1 : g) := ht.h_eq_coroot hα₂ he₂ hf₂
  have hex : ∃ x ∈ genWeightSpace g (α₁.1 : h → ℂ), ⁅e₂, x⁆ ≠ 0 := by
    by_contra! hzero
    obtain ⟨y₁, hy₁, hy₁_ne⟩ := α₁.1.exists_ne_zero
    have hprim₁ : ht.HasPrimitiveVectorWith y₁ (α₁.1 (IsKilling.coroot α₂.1)) :=
      { ne_zero := hy₁_ne
        lie_h := by rw [hh₂]; exact IsKilling.lie_eq_smul_of_mem_rootSpace hy₁ _
        lie_e := hzero y₁ hy₁ }
    obtain ⟨N₁, hN₁⟩ := hprim₁.exists_nat
    obtain ⟨z, hz, hz_ne⟩ := α₃.1.exists_ne_zero
    have hpow_e : ∀ k : ℕ, (toEnd ℂ g g e₂ ^ k) z ∈
        genWeightSpace g ((α₃.1 : h → ℂ) + k • (α₂.1 : h → ℂ)) := by
      intro k; induction k with
      | zero => simpa using hz
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
        have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace he₂ ih
        have hwt : (α₂.1 : h → ℂ) + ((α₃.1 : h → ℂ) + k • (α₂.1 : h → ℂ)) =
            (α₃.1 : h → ℂ) + (k + 1) • (α₂.1 : h → ℂ) := by
          ext t; simp; ring
        rwa [hwt] at hmem
    have hev0 : ∃ k : ℕ, (toEnd ℂ g g e₂ ^ k) z = 0 := by
      by_contra! hall_ne
      let wtOf : ℕ → Weight ℂ h g := fun k =>
        ⟨(α₃.1 : h → ℂ) + k • (α₂.1 : h → ℂ), fun hbot =>
          hall_ne k ((LieSubmodule.mem_bot _).mp (hbot ▸ hpow_e k))⟩
      have hinj : Function.Injective wtOf := by
        intro a b hab
        have hfun : (α₃.1 : h → ℂ) + a • (α₂.1 : h → ℂ) =
            (α₃.1 : h → ℂ) + b • (α₂.1 : h → ℂ) := congrArg (fun w : Weight ℂ h g => (w : h → ℂ)) hab
        have hcor : α₃.1 (IsKilling.coroot α₂.1) + a • α₂.1 (IsKilling.coroot α₂.1) =
            α₃.1 (IsKilling.coroot α₂.1) + b • α₂.1 (IsKilling.coroot α₂.1) :=
          congrFun hfun (IsKilling.coroot α₂.1)
        rw [add_right_inj, IsKilling.root_apply_coroot hα₂, nsmul_eq_mul, nsmul_eq_mul] at hcor
        have : (a : ℂ) * 2 = (b : ℂ) * 2 := hcor
        have habC : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ two_ne_zero this
        exact Nat.cast_injective habC
      exact Set.infinite_univ (Set.Finite.of_finite_image (Set.toFinite _) hinj.injOn)
    obtain ⟨m, hm_ne, hm_succ⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hz_ne hev0
    set u := (toEnd ℂ g g e₂ ^ m) z
    have hu_mem : u ∈ genWeightSpace g ((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ)) := hpow_e m
    have hprim_u : ht.HasPrimitiveVectorWith u
        (((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ)) (IsKilling.coroot α₂.1)) :=
      { ne_zero := hm_ne
        lie_h := by rw [hh₂]; exact IsKilling.lie_eq_smul_of_mem_rootSpace hu_mem _
        lie_e := by
          have : (toEnd ℂ g g e₂ ^ (m + 1)) z = ⁅e₂, u⁆ := by
            rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
          rw [← this, hm_succ] }
    have hN_val : ((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ)) (IsKilling.coroot α₂.1) =
        ((N₁ + 2 + 2 * m : ℕ) : ℂ) := by
      have h3 : α₃.1 (IsKilling.coroot α₂.1) = α₁.1 (IsKilling.coroot α₂.1) +
          α₂.1 (IsKilling.coroot α₂.1) := by
        have := congrArg (fun f : Module.Dual ℂ h => f (IsKilling.coroot α₂.1)) hadd
        simpa using this
      have hval : ((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ)) (IsKilling.coroot α₂.1) =
          α₃.1 (IsKilling.coroot α₂.1) + m • α₂.1 (IsKilling.coroot α₂.1) := rfl
      rw [hval, h3, hN₁, IsKilling.root_apply_coroot hα₂, nsmul_eq_mul]
      push_cast; ring
    have hpow_f : ∀ k : ℕ, (toEnd ℂ g g f₂ ^ k) u ∈
        genWeightSpace g ((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ) - k • (α₂.1 : h → ℂ)) := by
      intro k; induction k with
      | zero => simpa using hu_mem
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
        have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hf₂ ih
        have hwt : -(α₂.1 : h → ℂ) +
            ((α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ) - k • (α₂.1 : h → ℂ)) =
            (α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ) - (k + 1) • (α₂.1 : h → ℂ) := by
          ext t; simp; ring
        rwa [hwt] at hmem
    set x := (toEnd ℂ g g f₂ ^ (m + 1)) u
    have hx_mem : x ∈ genWeightSpace g (α₁.1 : h → ℂ) := by
      have hm1 := hpow_f (m + 1)
      have hwt : (α₃.1 : h → ℂ) + m • (α₂.1 : h → ℂ) - (m + 1) • (α₂.1 : h → ℂ) =
          (α₁.1 : h → ℂ) := by
        ext t
        have h3 := congrArg (fun f : Module.Dual ℂ h => f t) hadd
        simp only [LinearMap.add_apply, Weight.toLinear_apply] at h3
        simp only [Pi.sub_apply, Pi.add_apply, h3, add_nsmul, one_nsmul]
        ring
      rwa [hwt] at hm1
    have hfm_ne : (toEnd ℂ g g f₂ ^ m) u ≠ 0 :=
      hprim_u.pow_toEnd_f_ne_zero_of_eq_nat hN_val (by omega)
    have hlie := hprim_u.lie_e_pow_succ_toEnd_f m
    rw [hN_val] at hlie
    have hcoef_ne : (((m : ℂ) + 1) * (((N₁ + 2 + 2 * m : ℕ) : ℂ) - (m : ℂ))) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero m
      · have hsub : ((N₁ + 2 + 2 * m : ℕ) : ℂ) - (m : ℂ) = ((N₁ + 2 + m : ℕ) : ℂ) := by
          push_cast; ring
        rw [hsub]
        exact_mod_cast (show N₁ + 2 + m ≠ 0 by omega)
    have hx_ne : ⁅e₂, x⁆ ≠ 0 := by
      rw [hlie]
      exact smul_ne_zero hcoef_ne hfm_ne
    exact hx_ne (hzero x hx_mem)
  rcases hex with ⟨x, hx, hne⟩
  refine ⟨x, hx, hne, ?_⟩
  have hmem3 : ⁅e₂, x⁆ ∈ (genWeightSpace g (α₃.1 : h → ℂ)).toSubmodule := by
    have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace he₂ hx
    have hwt : (α₂.1 : h → ℂ) + (α₁.1 : h → ℂ) = (α₃.1 : h → ℂ) := by
      ext t
      have h3 := congrArg (fun f : Module.Dual ℂ h => f t) hadd
      simp only [LinearMap.add_apply, Weight.toLinear_apply] at h3
      simp [h3, add_comm]
    rwa [hwt] at hm
  have hfr : Module.finrank ℂ (genWeightSpace g (α₃.1 : h → ℂ)) = 1 :=
    IsKilling.finrank_rootSpace_eq_one α₃.1 hα₃
  have hspan_le : Submodule.span ℂ ({⁅e₂, x⁆} : Set g) ≤
      (genWeightSpace g (α₃.1 : h → ℂ)).toSubmodule :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem3
  have hspan_eq : Submodule.span ℂ ({⁅e₂, x⁆} : Set g) =
      (genWeightSpace g (α₃.1 : h → ℂ)).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hne]; exact hfr.symm)
  exact hspan_eq.ge

/-- If an operator representation kills `rootSpace h i` for all simple `i ∈ B.support`, then it
kills all of `posRootSubspace g h Ψ`. -/
lemma kill_posRootSubspace_of_simple (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {M : Type u} [AddCommGroup M] [Module ℂ (EnvAlg g)]
    [Module (EnvAlg g) M]
    (v : M)
    (hsimple : ∀ i : B.support, ∀ y ∈ genWeightSpace g (i.1.1 : h → ℂ),
      UniversalEnvelopingAlgebra.ι ℂ y • v = 0) :
    ∀ y ∈ posRootSubspace g h Ψ, UniversalEnvelopingAlgebra.ι ℂ y • v = 0 := by
  have hpos : ∀ α : h.root, B.IsPos α →
      ∀ y ∈ genWeightSpace g (α.1 : h → ℂ), UniversalEnvelopingAlgebra.ι ℂ y • v = 0 := by
    intro α hα
    refine RootPairing.Base.IsPos.induction_on_add (b := B)
      (p := fun β => ∀ y ∈ genWeightSpace g (β.1 : h → ℂ),
        UniversalEnvelopingAlgebra.ι ℂ y • v = 0)
      hα
      (fun i hi y hy => hsimple ⟨i, hi⟩ y hy)
      (fun α₁ α₂ α₃ hadd ih₁ h₂ => ?_)
    obtain ⟨h₂', e₂, f₂, ht, he₂, hf₂⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (LieSubalgebra.isNonZero_coe_root α₂)
    obtain ⟨x, hx, _, hle⟩ := posRoot_add_simple_lie α₁ α₂ α₃ hadd ht he₂ hf₂
    have hlie_kill : UniversalEnvelopingAlgebra.ι ℂ ⁅e₂, x⁆ • v = 0 := by
      have h1 : UniversalEnvelopingAlgebra.ι ℂ ⁅e₂, x⁆ =
          UniversalEnvelopingAlgebra.ι ℂ e₂ * UniversalEnvelopingAlgebra.ι ℂ x -
            UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ e₂ := by
        rw [iota_lie_eq]; abel
      rw [h1, sub_smul, mul_smul, mul_smul, ih₁ x hx, hsimple ⟨α₂, h₂⟩ e₂ he₂,
        smul_zero, smul_zero, sub_self]
    intro y hy
    rcases Submodule.mem_span_singleton.mp (hle hy) with ⟨c, rfl⟩
    rw [map_smul]
    have hsm : (c • UniversalEnvelopingAlgebra.ι ℂ ⁅e₂, x⁆) • v =
        (algebraMap ℂ (EnvAlg g) c * UniversalEnvelopingAlgebra.ι ℂ ⁅e₂, x⁆) • v := by
      rw [Algebra.smul_def]
    rw [hsm, mul_smul, hlie_kill, smul_zero]
  let K : Submodule ℂ g :=
    { carrier := {y | UniversalEnvelopingAlgebra.ι ℂ y • v = 0}
      add_mem' := fun {a b} ha hb => by
        change (UniversalEnvelopingAlgebra.ι ℂ (a + b)) • v = 0
        rw [map_add, add_smul, ha, hb, add_zero]
      zero_mem' := by
        change (UniversalEnvelopingAlgebra.ι ℂ (0 : g)) • v = 0
        rw [map_zero, zero_smul]
      smul_mem' := fun c a ha => by
        change (UniversalEnvelopingAlgebra.ι ℂ (c • a)) • v = 0
        rw [map_smul, Algebra.smul_def, mul_smul, ha, smul_zero] }
  have hle : posRootSubspace g h Ψ ≤ K :=
    iSup₂_le fun α hα y hy => hpos α (by rwa [hΨ] at hα) y hy
  exact fun y hy => hle hy

lemma exists_dual_root_pair (α : h.root) :
    ∃ e f : g, e ∈ genWeightSpace g (α.1 : h → ℂ) ∧
      f ∈ genWeightSpace g (-(α.1 : h → ℂ)) ∧
      e ≠ 0 ∧ f ≠ 0 ∧ killingForm ℂ g e f = 1 := by
  have hα : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
  obtain ⟨h₀, e, f', ht, he, hf'⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have he_ne : e ≠ 0 := ht.e_ne_zero
  have hex : ∃ f' ∈ genWeightSpace g (-(α.1 : h → ℂ)), killingForm ℂ g e f' ≠ 0 := by
    refine ⟨f', hf', fun hk0 => ?_⟩
    have hlie := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf'
    rw [hk0, zero_smul, ht.lie_e_f, ht.h_eq_coroot hα he hf'] at hlie
    have hc0 : IsKilling.coroot α.1 = 0 := Subtype.ext hlie
    have h2 := IsKilling.root_apply_coroot hα
    rw [hc0, map_zero] at h2
    exact two_ne_zero h2.symm
  rcases hex with ⟨f', hf', hne⟩
  refine ⟨e, (killingForm ℂ g e f')⁻¹ • f', he, Submodule.smul_mem _ _ hf', he_ne, ?_, ?_⟩
  · intro h0
    have : killingForm ℂ g e ((killingForm ℂ g e f')⁻¹ • f') = 0 := by rw [h0, map_zero]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne] at this
    exact one_ne_zero this
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]

lemma neg_root_of_root (α : h.root) : (-α.1) ∈ h.root := by
  have h1 : (-α.1).IsNonZero := (LieSubalgebra.isNonZero_coe_root α).neg
  simpa [LieSubalgebra.root] using h1

/-- Adapted triangular root/Cartan basis data for `(g, h, B)`. -/
structure TriData (g : Type u) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (B : (IsKilling.rootSystem h).Base) where
  m : ℕ
  r : ℕ
  posRoot : Fin m ≃ {α : h.root // B.IsPos α}
  simpIdx : Fin r ≃ B.support
  E : Fin m → g
  F : Fin m → g
  hE_mem : ∀ p : Fin m, E p ∈ genWeightSpace g ((posRoot p).1.1 : h → ℂ)
  hF_mem : ∀ p : Fin m, F p ∈ genWeightSpace g (-((posRoot p).1.1 : h → ℂ))
  hE_ne : ∀ p : Fin m, E p ≠ 0
  hF_ne : ∀ p : Fin m, F p ≠ 0
  hEF_kill : ∀ p : Fin m, killingForm ℂ g (E p) (F p) = 1

noncomputable def mkTriData (B : (IsKilling.rootSystem h).Base) : TriData g h B := by
  classical
  let posT := {α : h.root // B.IsPos α}
  let m := Fintype.card posT
  let r := Fintype.card B.support
  let ePos : Fin m ≃ posT := (Fintype.equivFin posT).symm
  let eSimp : Fin r ≃ B.support := (Fintype.equivFin B.support).symm
  choose E F hEm hFm hEn hFn hEF using fun p : Fin m => exists_dual_root_pair (ePos p).1
  exact ⟨m, r, ePos, eSimp, E, F, hEm, hFm, hEn, hFn, hEF⟩

/-- Simple coroot basis `H_0, ..., H_{r-1}` of `h`. -/
noncomputable def TriData.bH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    Module.Basis (Fin T.r) ℂ h :=
  B.toCoweightBasis.reindex T.simpIdx.symm

lemma TriData.bH_apply {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) (q : Fin T.r) :
    T.bH q = IsKilling.coroot (T.simpIdx q).1.1 := by
  simp [TriData.bH, B.toCoweightBasis_apply]

/-- Dual basis `H'_0, ..., H'_{r-1}` of `h` with respect to `(killingForm ℂ g).restrict h`. -/
noncomputable def TriData.bH' {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    Module.Basis (Fin T.r) ℂ h :=
  ((killingForm ℂ g).restrict h).dualBasis
    (by
      rw [LieAlgebra.restrict_killingForm]
      exact IsKilling.traceForm_cartan_nondegenerate ℂ g h)
    T.bH

lemma TriData.killing_bH_bH' {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (q₁ q₂ : Fin T.r) :
    killingForm ℂ g (T.bH q₁ : g) (T.bH' q₂ : g) = if q₁ = q₂ then 1 else 0 := by
  have hsymm : ((killingForm ℂ g).restrict h).IsSymm :=
    ⟨fun x y => LieModule.traceForm_comm ℂ g g (x : g) (y : g)⟩
  have h1 := ((killingForm ℂ g).restrict h).apply_dualBasis_left
    (by
      rw [LieAlgebra.restrict_killingForm]
      exact IsKilling.traceForm_cartan_nondegenerate ℂ g h)
    T.bH q₂ q₁
  rw [hsymm.eq] at h1
  simpa [TriData.bH', LinearMap.BilinForm.restrict_apply, eq_comm] using h1

lemma TriData.killing_bH'_bH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (q₁ q₂ : Fin T.r) :
    killingForm ℂ g (T.bH' q₁ : g) (T.bH q₂ : g) = if q₁ = q₂ then 1 else 0 := by
  rw [LieModule.traceForm_comm ℂ g g, T.killing_bH_bH']
  simp [eq_comm]

/-- Ordered triangular basis vector of `g`: `F_0..F_{m-1}, H_0..H_{r-1}, E_0..E_{m-1}`. -/
noncomputable def TriData.triVec {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (idx : Fin (T.m + T.r + T.m)) : g :=
  if h1 : idx.1 < T.m then
    T.F ⟨idx.1, h1⟩
  else if h2 : idx.1 < T.m + T.r then
    (T.bH ⟨idx.1 - T.m, by omega⟩ : g)
  else
    T.E ⟨idx.1 - (T.m + T.r), by omega⟩

noncomputable def TriData.idxF {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (p : Fin T.m) : Fin (T.m + T.r + T.m) :=
  ⟨p.1, by omega⟩

noncomputable def TriData.idxH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (q : Fin T.r) : Fin (T.m + T.r + T.m) :=
  ⟨T.m + q.1, by omega⟩

noncomputable def TriData.idxE {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (p : Fin T.m) : Fin (T.m + T.r + T.m) :=
  ⟨T.m + T.r + p.1, by omega⟩

lemma TriData.triVec_idxF {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) (p : Fin T.m) :
    T.triVec (T.idxF p) = T.F p := by
  simp [triVec, idxF, p.2]

lemma TriData.triVec_idxH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) (q : Fin T.r) :
    T.triVec (T.idxH q) = (T.bH q : g) := by
  have h1 : ¬ (T.m + q.1 < T.m) := by omega
  have h2 : T.m + q.1 < T.m + T.r := by omega
  simp [triVec, idxH, h1, h2]

lemma TriData.triVec_idxE {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) (p : Fin T.m) :
    T.triVec (T.idxE p) = T.E p := by
  have h1 : ¬ (T.m + T.r + p.1 < T.m) := by omega
  have h2 : ¬ (T.m + T.r + p.1 < T.m + T.r) := by omega
  have hsub : T.m + T.r + p.1 - (T.m + T.r) = p.1 := by omega
  simp [triVec, idxE, h1, h2, hsub]

/-- Weight function `h → ℂ` of `T.triVec idx`. -/
noncomputable def TriData.triWt {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (idx : Fin (T.m + T.r + T.m)) : h → ℂ :=
  if h1 : idx.1 < T.m then
    -((T.posRoot ⟨idx.1, h1⟩).1.1 : h → ℂ)
  else if _ : idx.1 < T.m + T.r then
    0
  else
    ((T.posRoot ⟨idx.1 - (T.m + T.r), by omega⟩).1.1 : h → ℂ)

lemma TriData.triVec_mem_wt {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (idx : Fin (T.m + T.r + T.m)) :
    T.triVec idx ∈ genWeightSpace g (T.triWt idx) := by
  unfold triVec triWt
  split_ifs with h1 h2
  · exact T.hF_mem ⟨idx.1, h1⟩
  · change _ ∈ (rootSpace h 0).toSubmodule; rw [LieAlgebra.rootSpace_zero_eq]
    exact (T.bH ⟨idx.1 - T.m, by omega⟩).2
  · exact T.hE_mem ⟨idx.1 - (T.m + T.r), by omega⟩

lemma TriData.root_dichotomy {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (α : h.root) :
    (∃ p : Fin T.m, (α.1 : h → ℂ) = ((T.posRoot p).1.1 : h → ℂ)) ∨
    (∃ p : Fin T.m, (α.1 : h → ℂ) = -((T.posRoot p).1.1 : h → ℂ)) := by
  by_cases hpos : B.IsPos α
  · left
    refine ⟨T.posRoot.symm ⟨α, hpos⟩, ?_⟩
    simp
  · right
    let negα : h.root := ⟨-α.1, neg_root_of_root α⟩
    have hneg_eq : (IsKilling.rootSystem h).root negα = -(IsKilling.rootSystem h).root α := by
      ext x; rfl
    have hneg_pos : B.IsPos negα := by
      rcases B.exists_root_eq_sum_int α with ⟨f, _, _, hf⟩
      have h1 : B.height α = ∑ j ∈ B.support, f j := B.height_eq_sum hf
      have hf' : (IsKilling.rootSystem h).root negα =
          ∑ j ∈ B.support, (-f j) • (IsKilling.rootSystem h).root j := by
        rw [hneg_eq, hf, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp
      have h2 : B.height negα = -(B.height α) := by
        rw [B.height_eq_sum hf', h1, Finset.sum_neg_distrib]
      have hne : B.height α ≠ 0 := B.height_ne_zero α
      change 0 < B.height negα
      change ¬ (0 < B.height α) at hpos
      omega
    refine ⟨T.posRoot.symm ⟨negα, hneg_pos⟩, ?_⟩
    simp [negα]

lemma TriData.pos_ne_neg {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (p₁ p₂ : Fin T.m) :
    ((T.posRoot p₁).1.1 : h → ℂ) ≠ -((T.posRoot p₂).1.1 : h → ℂ) := by
  intro heq
  have h1 : (IsKilling.rootSystem h).root (T.posRoot p₁).1 =
      -(IsKilling.rootSystem h).root (T.posRoot p₂).1 := by
    ext x; exact congrFun heq x
  rcases B.exists_root_eq_sum_int (T.posRoot p₂).1 with ⟨f, _, _, hf⟩
  have hht2 : B.height (T.posRoot p₂).1 = ∑ j ∈ B.support, f j := B.height_eq_sum hf
  have hf1 : (IsKilling.rootSystem h).root (T.posRoot p₁).1 =
      ∑ j ∈ B.support, (-f j) • (IsKilling.rootSystem h).root j := by
    rw [h1, hf, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hht1 : B.height (T.posRoot p₁).1 = -B.height (T.posRoot p₂).1 := by
    rw [B.height_eq_sum hf1, hht2, Finset.sum_neg_distrib]
  have hp1 : 0 < B.height (T.posRoot p₁).1 := (T.posRoot p₁).2
  have hp2 : 0 < B.height (T.posRoot p₂).1 := (T.posRoot p₂).2
  omega

/-- The ordered triangular basis `(F, H, E)` of `g`. -/
noncomputable def TriData.triBasis {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    Module.Basis (Fin (T.m + T.r + T.m)) ℂ g := by
  refine Module.Basis.mk (v := T.triVec) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hsplit :
        (∑ p : Fin T.m, c (T.idxF p) • T.F p) +
        (∑ q : Fin T.r, c (T.idxH q) • (T.bH q : g)) +
        (∑ p : Fin T.m, c (T.idxE p) • T.E p) = 0 := by
      rw [← hsum]
      let eSplit : (Fin T.m ⊕ Fin T.r) ⊕ Fin T.m ≃ Fin (T.m + T.r + T.m) :=
        ((finSumFinEquiv (m := T.m) (n := T.r)).sumCongr (Equiv.refl (Fin T.m))).trans
          (finSumFinEquiv (m := T.m + T.r) (n := T.m))
      have hcomp : ∑ s : (Fin T.m ⊕ Fin T.r) ⊕ Fin T.m, c (eSplit s) • T.triVec (eSplit s) =
          ∑ idx : Fin (T.m + T.r + T.m), c idx • T.triVec idx :=
        Equiv.sum_comp eSplit (fun idx => c idx • T.triVec idx)
      rw [← hcomp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hs1 : ∑ p : Fin T.m, c (eSplit (Sum.inl (Sum.inl p))) •
          T.triVec (eSplit (Sum.inl (Sum.inl p))) = ∑ p : Fin T.m, c (T.idxF p) • T.F p :=
        Finset.sum_congr rfl fun p _ => by
          have he : eSplit (Sum.inl (Sum.inl p)) = T.idxF p := by ext; simp [eSplit, idxF]
          rw [he, T.triVec_idxF]
      have hs2 : ∑ q : Fin T.r, c (eSplit (Sum.inl (Sum.inr q))) •
          T.triVec (eSplit (Sum.inl (Sum.inr q))) = ∑ q : Fin T.r, c (T.idxH q) • (T.bH q : g) :=
        Finset.sum_congr rfl fun q _ => by
          have he : eSplit (Sum.inl (Sum.inr q)) = T.idxH q := by ext; simp [eSplit, idxH]
          rw [he, T.triVec_idxH]
      have hs3 : ∑ p : Fin T.m, c (eSplit (Sum.inr p)) •
          T.triVec (eSplit (Sum.inr p)) = ∑ p : Fin T.m, c (T.idxE p) • T.E p :=
        Finset.sum_congr rfl fun p _ => by
          have he : eSplit (Sum.inr p) = T.idxE p := by ext; simp [eSplit, idxE]
          rw [he, T.triVec_idxE]
      rw [hs1, hs2, hs3]
    classical
    have hindep := LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace (R := ℂ) (L := h) (M := g))
    let u : (h → ℂ) → g := fun χ =>
      if hF : ∃ p : Fin T.m, χ = -((T.posRoot p).1.1 : h → ℂ) then
        c (T.idxF (Classical.choose hF)) • T.F (Classical.choose hF)
      else if h0 : χ = 0 then
        ∑ q : Fin T.r, c (T.idxH q) • (T.bH q : g)
      else if hE : ∃ p : Fin T.m, χ = ((T.posRoot p).1.1 : h → ℂ) then
        c (T.idxE (Classical.choose hE)) • T.E (Classical.choose hE)
      else 0
    have hF_inj : Function.Injective (fun p : Fin T.m => -((T.posRoot p).1.1 : h → ℂ)) := by
      intro p₁ p₂ h12
      apply T.posRoot.injective; apply Subtype.ext; apply Subtype.ext; ext x
      exact neg_injective (congrFun h12 x)
    have hE_inj : Function.Injective (fun p : Fin T.m => ((T.posRoot p).1.1 : h → ℂ)) := by
      intro p₁ p₂ h12
      apply T.posRoot.injective; apply Subtype.ext; apply Subtype.ext; ext x
      exact congrFun h12 x
    have hF_ne0 : ∀ p : Fin T.m, -((T.posRoot p).1.1 : h → ℂ) ≠ 0 := by
      intro p h0
      exact (LieSubalgebra.isNonZero_coe_root (T.posRoot p).1) (neg_eq_zero.mp h0)
    have hE_ne0 : ∀ p : Fin T.m, ((T.posRoot p).1.1 : h → ℂ) ≠ 0 := fun p =>
      LieSubalgebra.isNonZero_coe_root (T.posRoot p).1
    have huF : ∀ p : Fin T.m,
        u (-((T.posRoot p).1.1 : h → ℂ)) = c (T.idxF p) • T.F p := by
      intro p
      have hex : ∃ p' : Fin T.m, -((T.posRoot p).1.1 : h → ℂ) = -((T.posRoot p').1.1 : h → ℂ) :=
        ⟨p, rfl⟩
      have hch : Classical.choose hex = p := hF_inj (Classical.choose_spec hex).symm
      simp only [u, dif_pos hex, hch]
    have hu0 : u 0 = ∑ q : Fin T.r, c (T.idxH q) • (T.bH q : g) := by
      have hnF : ¬ ∃ p : Fin T.m, (0 : h → ℂ) = -((T.posRoot p).1.1 : h → ℂ) := by
        rintro ⟨p, hp⟩; exact hF_ne0 p hp.symm
      simp only [u, dif_neg hnF, ↓reduceDIte]
    have huE : ∀ p : Fin T.m,
        u ((T.posRoot p).1.1 : h → ℂ) = c (T.idxE p) • T.E p := by
      intro p
      have hnF : ¬ ∃ p' : Fin T.m,
          ((T.posRoot p).1.1 : h → ℂ) = -((T.posRoot p').1.1 : h → ℂ) := by
        rintro ⟨p', hp'⟩; exact T.pos_ne_neg p p' hp'
      have hex : ∃ p' : Fin T.m, ((T.posRoot p).1.1 : h → ℂ) = ((T.posRoot p').1.1 : h → ℂ) :=
        ⟨p, rfl⟩
      have hch : Classical.choose hex = p := hE_inj (Classical.choose_spec hex).symm
      simp only [u, dif_neg hnF, dif_neg (hE_ne0 p), dif_pos hex, hch]
    have hu_mem : ∀ χ : h → ℂ, u χ ∈ (genWeightSpace g χ).toSubmodule := by
      intro χ
      by_cases hF : ∃ p : Fin T.m, χ = -((T.posRoot p).1.1 : h → ℂ)
      · rcases hF with ⟨p, rfl⟩
        rw [huF p]; exact Submodule.smul_mem _ _ (T.hF_mem p)
      · by_cases h0 : χ = 0
        · subst h0; rw [hu0]; change _ ∈ (rootSpace h 0).toSubmodule; rw [LieAlgebra.rootSpace_zero_eq]
          exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (T.bH q).2
        · by_cases hE : ∃ p : Fin T.m, χ = ((T.posRoot p).1.1 : h → ℂ)
          · rcases hE with ⟨p, rfl⟩
            rw [huE p]; exact Submodule.smul_mem _ _ (T.hE_mem p)
          · simp only [u, dif_neg hF, dif_neg h0, dif_neg hE, Submodule.zero_mem]
    classical
    let sF : Finset (h → ℂ) := Finset.univ.image (fun p : Fin T.m => -((T.posRoot p).1.1 : h → ℂ))
    let s0 : Finset (h → ℂ) := {0}
    let sE : Finset (h → ℂ) := Finset.univ.image (fun p : Fin T.m => ((T.posRoot p).1.1 : h → ℂ))
    have hd1 : Disjoint sF s0 := by
      rw [Finset.disjoint_left]
      intro χ hχ h0; rw [Finset.mem_singleton] at h0
      rcases Finset.mem_image.mp hχ with ⟨p, _, hp⟩
      exact hF_ne0 p (hp.trans h0)
    have hd2 : Disjoint (sF ∪ s0) sE := by
      rw [Finset.disjoint_left]
      intro χ hχ hE
      rcases Finset.mem_image.mp hE with ⟨p₂, _, rfl⟩
      rcases Finset.mem_union.mp hχ with hF | h0
      · rcases Finset.mem_image.mp hF with ⟨p₁, _, hp₁⟩
        exact T.pos_ne_neg p₂ p₁ hp₁.symm
      · exact hE_ne0 p₂ (Finset.mem_singleton.mp h0)
    let S : Finset (h → ℂ) := (sF ∪ s0) ∪ sE
    have hS_sum : ∑ χ ∈ S, u χ = 0 := by
      rw [Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_image (fun p₁ _ p₂ _ h12 => hF_inj h12),
        Finset.sum_singleton,
        Finset.sum_image (fun p₁ _ p₂ _ h12 => hE_inj h12)]
      simp only [huF, hu0, huE]
      exact hsplit
    have hall0 : ∀ χ ∈ S, u χ = 0 := by
      intro χ hχ
      have hux : u χ ∈ (genWeightSpace g χ).toSubmodule := hu_mem χ
      have hneg : u χ = -(∑ χ' ∈ S.erase χ, u χ') := by
        have := Finset.add_sum_erase S u hχ
        rw [hS_sum] at this
        exact eq_neg_of_add_eq_zero_left this
      have hoth : u χ ∈ ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), (genWeightSpace g χ').toSubmodule := by
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun χ' hχ' =>
          Submodule.mem_iSup_of_mem χ'
            (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hχ').1 (hu_mem χ')))
      exact Submodule.disjoint_def.mp (hindep χ) (u χ) hux hoth
    have hcF : ∀ p : Fin T.m, c (T.idxF p) = 0 := by
      intro p
      have hm : -((T.posRoot p).1.1 : h → ℂ) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      have h0 := hall0 _ hm
      rw [huF p] at h0
      exact (smul_eq_zero.mp h0).resolve_right (T.hF_ne p)
    have hcE : ∀ p : Fin T.m, c (T.idxE p) = 0 := by
      intro p
      have hm : ((T.posRoot p).1.1 : h → ℂ) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      have h0 := hall0 _ hm
      rw [huE p] at h0
      exact (smul_eq_zero.mp h0).resolve_right (T.hE_ne p)
    have hcH : ∀ q : Fin T.r, c (T.idxH q) = 0 := by
      have hm : (0 : h → ℂ) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
      have h0 := hall0 _ hm
      rw [hu0] at h0
      have hh0 : ∑ q : Fin T.r, c (T.idxH q) • T.bH q = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum] using h0
      exact Fintype.linearIndependent_iff.mp T.bH.linearIndependent _ hh0
    intro idx
    by_cases h1 : idx.1 < T.m
    · have : idx = T.idxF ⟨idx.1, h1⟩ := by ext; rfl
      rw [this]; exact hcF _
    · by_cases h2 : idx.1 < T.m + T.r
      · have : idx = T.idxH ⟨idx.1 - T.m, by omega⟩ := by ext; simp [idxH]; omega
        rw [this]; exact hcH _
      · have : idx = T.idxE ⟨idx.1 - (T.m + T.r), by omega⟩ := by ext; simp [idxE]; omega
        rw [this]; exact hcE _
  · let M := Submodule.span ℂ (Set.range T.triVec)
    have htop := iSup_genWeightSpace_eq_top' ℂ h g
    change ⊤ ≤ M
    rw [top_le_iff]
    have hle : ∀ w : Weight ℂ h g, (genWeightSpace g (w : h → ℂ)).toSubmodule ≤ M := by
      intro w
      by_cases hw : w.IsZero
      · rw [hw.eq]; change (rootSpace h 0).toSubmodule ≤ M; rw [LieAlgebra.rootSpace_zero_eq]
        intro x hx
        have hrepr := T.bH.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ q : Fin T.r, T.bH.repr ⟨x, hx⟩ q • T.triVec (T.idxH q) := by
          have h1 := congrArg (fun z : h => (z : g)) hrepr.symm
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          exact h1.trans (Finset.sum_congr rfl fun q _ => by change _ • (T.bH q : g) = _; rw [← T.triVec_idxH])
        rw [hx']
        exact M.sum_mem fun q _ => M.smul_mem _ (Submodule.subset_span ⟨T.idxH q, rfl⟩)
      · let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
        rcases T.root_dichotomy α with ⟨p, hp⟩ | ⟨p, hp⟩
        · have hfr : Module.finrank ℂ (genWeightSpace g ((T.posRoot p).1.1 : h → ℂ)) = 1 :=
            IsKilling.finrank_rootSpace_eq_one _ (LieSubalgebra.isNonZero_coe_root (T.posRoot p).1)
          have hsp : Submodule.span ℂ ({T.E p} : Set g) =
              (genWeightSpace g ((T.posRoot p).1.1 : h → ℂ)).toSubmodule :=
            Submodule.eq_of_le_of_finrank_eq
              ((Submodule.span_singleton_le_iff_mem _ _).mpr (T.hE_mem p))
              (by rw [finrank_span_singleton (T.hE_ne p)]; exact hfr.symm)
          change (genWeightSpace g (α.1 : h → ℂ)).toSubmodule ≤ M
          rw [hp, ← hsp, Submodule.span_singleton_le_iff_mem _ _, ← T.triVec_idxE p]
          exact Submodule.subset_span ⟨T.idxE p, rfl⟩
        · have hfr : Module.finrank ℂ (genWeightSpace g (-((T.posRoot p).1.1 : h → ℂ))) = 1 :=
            IsKilling.finrank_rootSpace_eq_one (-((T.posRoot p).1.1))
              (LieSubalgebra.isNonZero_coe_root (T.posRoot p).1).neg
          have hsp : Submodule.span ℂ ({T.F p} : Set g) =
              (genWeightSpace g (-((T.posRoot p).1.1 : h → ℂ))).toSubmodule :=
            Submodule.eq_of_le_of_finrank_eq
              ((Submodule.span_singleton_le_iff_mem _ _).mpr (T.hF_mem p))
              (by rw [finrank_span_singleton (T.hF_ne p)]; exact hfr.symm)
          change (genWeightSpace g (α.1 : h → ℂ)).toSubmodule ≤ M
          rw [hp, ← hsp, Submodule.span_singleton_le_iff_mem _ _, ← T.triVec_idxF p]
          exact Submodule.subset_span ⟨T.idxF p, rfl⟩
    rw [eq_top_iff]
    have hsup : (⨆ w : Weight ℂ h g, genWeightSpace g (w : h → ℂ)).toSubmodule = ⊤ := by
      rw [htop]; rfl
    rw [← hsup, LieSubmodule.iSup_toSubmodule]
    exact iSup_le hle

lemma TriData.triBasis_apply {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (idx : Fin (T.m + T.r + T.m)) : T.triBasis idx = T.triVec idx :=
  Module.Basis.mk_apply _ _ idx

lemma TriData.posRootSubspace_eq_span {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) :
    posRootSubspace g h Ψ = Submodule.span ℂ (Set.range T.E) := by
  apply le_antisymm
  · refine iSup₂_le fun α hα => ?_
    let p : Fin T.m := T.posRoot.symm ⟨α, by rwa [hΨ] at hα⟩
    have hp : (T.posRoot p).1 = α := by simp [p]
    have hfr : Module.finrank ℂ (genWeightSpace g ((T.posRoot p).1.1 : h → ℂ)) = 1 :=
      IsKilling.finrank_rootSpace_eq_one _ (LieSubalgebra.isNonZero_coe_root (T.posRoot p).1)
    have hsp : Submodule.span ℂ ({T.E p} : Set g) =
        (genWeightSpace g ((T.posRoot p).1.1 : h → ℂ)).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (T.hE_mem p))
        (by rw [finrank_span_singleton (T.hE_ne p)]; exact hfr.symm)
    rw [← hp, ← hsp, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨p, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hmem : (T.posRoot p).1 ∈ Ψ := by rw [hΨ]; exact (T.posRoot p).2
    exact Submodule.mem_iSup_of_mem (T.posRoot p).1 (Submodule.mem_iSup_of_mem hmem (T.hE_mem p))

lemma TriData.negRootSubspace_eq_span {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) :
    negRootSubspace g h Ψ = Submodule.span ℂ (Set.range T.F) := by
  apply le_antisymm
  · refine iSup₂_le fun α hα => ?_
    let p : Fin T.m := T.posRoot.symm ⟨α, by rwa [hΨ] at hα⟩
    have hp : (T.posRoot p).1 = α := by simp [p]
    have hfr : Module.finrank ℂ (genWeightSpace g (-((T.posRoot p).1.1 : h → ℂ))) = 1 :=
      IsKilling.finrank_rootSpace_eq_one (-((T.posRoot p).1.1))
        (LieSubalgebra.isNonZero_coe_root (T.posRoot p).1).neg
    have hsp : Submodule.span ℂ ({T.F p} : Set g) =
        (genWeightSpace g (-((T.posRoot p).1.1 : h → ℂ))).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (T.hF_mem p))
        (by rw [finrank_span_singleton (T.hF_ne p)]; exact hfr.symm)
    rw [← hp, ← hsp, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨p, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hmem : (T.posRoot p).1 ∈ Ψ := by rw [hΨ]; exact (T.posRoot p).2
    exact Submodule.mem_iSup_of_mem (T.posRoot p).1 (Submodule.mem_iSup_of_mem hmem (T.hF_mem p))

/-- The positive nilpotent Lie subalgebra `n⁺` of `g`. -/
noncomputable def posNilSubalg (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) : LieSubalgebra ℂ g :=
  { posRootSubspace g h Ψ with
    lie_mem' := fun {x y} hx hy => by
      have hpair : ∀ (α β : h.root), α ∈ Ψ → β ∈ Ψ →
          ∀ a ∈ (genWeightSpace g (α.1 : h → ℂ)).toSubmodule,
          ∀ b ∈ (genWeightSpace g (β.1 : h → ℂ)).toSubmodule,
          ⁅a, b⁆ ∈ posRootSubspace g h Ψ := by
        intro α β hα hβ a ha b hb
        have hposα : B.IsPos α := by rwa [hΨ] at hα
        have hposβ : B.IsPos β := by rwa [hΨ] at hβ
        have hab := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
        by_cases hbot : genWeightSpace g ((α.1 : h → ℂ) + (β.1 : h → ℂ)) = ⊥
        · rw [hbot, LieSubmodule.mem_bot] at hab
          rw [hab]; exact Submodule.zero_mem _
        · let w : Weight ℂ h g := ⟨(α.1 : h → ℂ) + (β.1 : h → ℂ), hbot⟩
          have hw_nz : w.IsNonZero := by
            intro h0
            have h1 : (IsKilling.rootSystem h).root α = -(IsKilling.rootSystem h).root β := by
              ext t
              have := congrFun h0.eq t
              change α.1 t + β.1 t = 0 at this
              change α.1 t = -(β.1 t); linear_combination this
            rcases B.exists_root_eq_sum_int β with ⟨f, _, _, hf⟩
            have hfα : (IsKilling.rootSystem h).root α =
                ∑ j ∈ B.support, (-f j) • (IsKilling.rootSystem h).root j := by
              rw [h1, hf, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by simp
            have hht : B.height α = -B.height β := by
              rw [B.height_eq_sum hfα, B.height_eq_sum hf, Finset.sum_neg_distrib]
            have : 0 < B.height α := hposα
            have : 0 < B.height β := hposβ
            omega
          let γ : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw_nz⟩
          have hγ_add : (IsKilling.rootSystem h).root γ =
              (IsKilling.rootSystem h).root α + (IsKilling.rootSystem h).root β := by
            ext t; rfl
          have hγ_pos : γ ∈ Ψ := by rw [hΨ]; exact hposα.add hposβ hγ_add
          exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγ_pos hab)
      have hleft : ∀ a ∈ posRootSubspace g h Ψ,
          ∀ β ∈ Ψ, ∀ b ∈ (genWeightSpace g (β.1 : h → ℂ)).toSubmodule,
          ⁅a, b⁆ ∈ posRootSubspace g h Ψ := by
        intro a ha β hβ b hb
        let S : Submodule ℂ g :=
          { carrier := {z | ⁅z, b⁆ ∈ posRootSubspace g h Ψ}
            add_mem' := fun {u v} hu hv => by
              show ⁅u + v, b⁆ ∈ posRootSubspace g h Ψ
              rw [add_lie]; exact Submodule.add_mem _ hu hv
            zero_mem' := by
              show ⁅(0 : g), b⁆ ∈ posRootSubspace g h Ψ
              rw [zero_lie]; exact Submodule.zero_mem _
            smul_mem' := fun c u hu => by
              show ⁅c • u, b⁆ ∈ posRootSubspace g h Ψ
              rw [smul_lie]; exact Submodule.smul_mem _ c hu }
        exact (iSup₂_le (fun α hα z hz => hpair α β hα hβ z hz b hb) : posRootSubspace g h Ψ ≤ S) ha
      let S' : Submodule ℂ g :=
        { carrier := {z | ⁅x, z⁆ ∈ posRootSubspace g h Ψ}
          add_mem' := fun {u v} hu hv => by
            show ⁅x, u + v⁆ ∈ posRootSubspace g h Ψ
            rw [lie_add]; exact Submodule.add_mem _ hu hv
          zero_mem' := by
            show ⁅x, (0 : g)⁆ ∈ posRootSubspace g h Ψ
            rw [lie_zero]; exact Submodule.zero_mem _
          smul_mem' := fun c u hu => by
            show ⁅x, c • u⁆ ∈ posRootSubspace g h Ψ
            rw [lie_smul]; exact Submodule.smul_mem _ c hu }
      exact (iSup₂_le (fun β hβ z hz => hleft x hx β hβ z hz) : posRootSubspace g h Ψ ≤ S') hy }

/-- The negative nilpotent Lie subalgebra `n⁻` of `g`. -/
noncomputable def negNilSubalg (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) : LieSubalgebra ℂ g :=
  { negRootSubspace g h Ψ with
    lie_mem' := fun {x y} hx hy => by
      have hpair : ∀ (α β : h.root), α ∈ Ψ → β ∈ Ψ →
          ∀ a ∈ (genWeightSpace g (-(α.1 : h → ℂ))).toSubmodule,
          ∀ b ∈ (genWeightSpace g (-(β.1 : h → ℂ))).toSubmodule,
          ⁅a, b⁆ ∈ negRootSubspace g h Ψ := by
        intro α β hα hβ a ha b hb
        have hposα : B.IsPos α := by rwa [hΨ] at hα
        have hposβ : B.IsPos β := by rwa [hΨ] at hβ
        have hab := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
        by_cases hbot : genWeightSpace g (-(α.1 : h → ℂ) + -(β.1 : h → ℂ)) = ⊥
        · rw [hbot, LieSubmodule.mem_bot] at hab
          rw [hab]; exact Submodule.zero_mem _
        · let w : Weight ℂ h g := ⟨-(α.1 : h → ℂ) + -(β.1 : h → ℂ), hbot⟩
          have hw_nz : w.IsNonZero := by
            intro h0
            have h1 : (IsKilling.rootSystem h).root α = -(IsKilling.rootSystem h).root β := by
              ext t
              have := congrFun h0.eq t
              change -(α.1 t) + -(β.1 t) = 0 at this
              change α.1 t = -(β.1 t); linear_combination -this
            rcases B.exists_root_eq_sum_int β with ⟨f, _, _, hf⟩
            have hfα : (IsKilling.rootSystem h).root α =
                ∑ j ∈ B.support, (-f j) • (IsKilling.rootSystem h).root j := by
              rw [h1, hf, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by simp
            have hht : B.height α = -B.height β := by
              rw [B.height_eq_sum hfα, B.height_eq_sum hf, Finset.sum_neg_distrib]
            have : 0 < B.height α := hposα
            have : 0 < B.height β := hposβ
            omega
          let γ : h.root := ⟨-w, by have h1 : (-w).IsNonZero := hw_nz.neg; simpa [LieSubalgebra.root] using h1⟩
          have hγ_add : (IsKilling.rootSystem h).root γ =
              (IsKilling.rootSystem h).root α + (IsKilling.rootSystem h).root β := by
            ext t; change -(-(α.1 t) + -(β.1 t)) = α.1 t + β.1 t; ring
          have hγ_pos : γ ∈ Ψ := by rw [hΨ]; exact hposα.add hposβ hγ_add
          have hwt : -(γ.1 : h → ℂ) = -(α.1 : h → ℂ) + -(β.1 : h → ℂ) := by
            ext t
            have hgt : γ.1 t = α.1 t + β.1 t := by
              simpa using congrArg (fun f : Module.Dual ℂ h => f t) hγ_add
            change -(γ.1 t) = -(α.1 t) + -(β.1 t)
            rw [hgt]; ring
          rw [← hwt] at hab
          exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγ_pos hab)
      have hleft : ∀ a ∈ negRootSubspace g h Ψ,
          ∀ β ∈ Ψ, ∀ b ∈ (genWeightSpace g (-(β.1 : h → ℂ))).toSubmodule,
          ⁅a, b⁆ ∈ negRootSubspace g h Ψ := by
        intro a ha β hβ b hb
        let S : Submodule ℂ g :=
          { carrier := {z | ⁅z, b⁆ ∈ negRootSubspace g h Ψ}
            add_mem' := fun {u v} hu hv => by
              show ⁅u + v, b⁆ ∈ negRootSubspace g h Ψ
              rw [add_lie]; exact Submodule.add_mem _ hu hv
            zero_mem' := by
              show ⁅(0 : g), b⁆ ∈ negRootSubspace g h Ψ
              rw [zero_lie]; exact Submodule.zero_mem _
            smul_mem' := fun c u hu => by
              show ⁅c • u, b⁆ ∈ negRootSubspace g h Ψ
              rw [smul_lie]; exact Submodule.smul_mem _ c hu }
        exact (iSup₂_le (fun α hα z hz => hpair α β hα hβ z hz b hb) : negRootSubspace g h Ψ ≤ S) ha
      let S' : Submodule ℂ g :=
        { carrier := {z | ⁅x, z⁆ ∈ negRootSubspace g h Ψ}
          add_mem' := fun {u v} hu hv => by
            show ⁅x, u + v⁆ ∈ negRootSubspace g h Ψ
            rw [lie_add]; exact Submodule.add_mem _ hu hv
          zero_mem' := by
            show ⁅x, (0 : g)⁆ ∈ negRootSubspace g h Ψ
            rw [lie_zero]; exact Submodule.zero_mem _
          smul_mem' := fun c u hu => by
            show ⁅x, c • u⁆ ∈ negRootSubspace g h Ψ
            rw [lie_smul]; exact Submodule.smul_mem _ c hu }
      exact (iSup₂_le (fun β hβ z hz => hleft x hx β hβ z hz) : negRootSubspace g h Ψ ≤ S') hy }

end RootData

/-! ## Section 3: Triangular PBW factorization, Harish-Chandra projection, and polynomials -/

section HarishChandra

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
variable {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra]

/-- Multi-index decomposition `(I, J, K)` for `Fin (T.m + T.r + T.m) →₀ ℕ`. -/
noncomputable def TriData.partF {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) : Fin T.m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => M (T.idxF p))

noncomputable def TriData.partH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) : Fin T.r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun q => M (T.idxH q))

noncomputable def TriData.partE {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) : Fin T.m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => M (T.idxE p))

noncomputable def TriData.joinIdx {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (I : Fin T.m →₀ ℕ) (J : Fin T.r →₀ ℕ) (K : Fin T.m →₀ ℕ) :
    Fin (T.m + T.r + T.m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun idx =>
    if h1 : idx.1 < T.m then I ⟨idx.1, h1⟩
    else if h2 : idx.1 < T.m + T.r then J ⟨idx.1 - T.m, by omega⟩
    else K ⟨idx.1 - (T.m + T.r), by omega⟩

lemma TriData.join_parts {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) :
    T.joinIdx (T.partF M) (T.partH M) (T.partE M) = M := by
  ext idx
  change (if h1 : idx.1 < T.m then T.partF M ⟨idx.1, h1⟩
    else if h2 : idx.1 < T.m + T.r then T.partH M ⟨idx.1 - T.m, by omega⟩
    else T.partE M ⟨idx.1 - (T.m + T.r), by omega⟩) = M idx
  simp only [partF, partH, partE, Finsupp.equivFunOnFinite_symm_apply_apply]
  split_ifs with h1 h2
  · congr 1
  · congr 1; ext; simp [idxH]; omega
  · congr 1; ext; simp [idxE]; omega

lemma TriData.partF_join {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (I : Fin T.m →₀ ℕ) (J : Fin T.r →₀ ℕ) (K : Fin T.m →₀ ℕ) :
    T.partF (T.joinIdx I J K) = I := by
  ext p; simp [partF, joinIdx, idxF]

lemma TriData.partH_join {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (I : Fin T.m →₀ ℕ) (J : Fin T.r →₀ ℕ) (K : Fin T.m →₀ ℕ) :
    T.partH (T.joinIdx I J K) = J := by
  ext q
  have h1 : ¬ (T.m + q.1 < T.m) := by omega
  have h2 : T.m + q.1 < T.m + T.r := by omega
  simp [partH, joinIdx, idxH]

lemma TriData.partE_join {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (I : Fin T.m →₀ ℕ) (J : Fin T.r →₀ ℕ) (K : Fin T.m →₀ ℕ) :
    T.partE (T.joinIdx I J K) = K := by
  ext p
  have h1 : ¬ (T.m + T.r + p.1 < T.m) := by omega
  have h2 : ¬ (T.m + T.r + p.1 < T.m + T.r) := by omega
  have hsub : T.m + T.r + p.1 - (T.m + T.r) = p.1 := by omega
  simp [partE, joinIdx, idxE, h1]

/-- Ordered monomials in `F`, `H`, and `E`. -/
noncomputable def TriData.monF {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (I : Fin T.m →₀ ℕ) : EnvAlg g :=
  ((List.finRange T.m).map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^ I p)).prod

noncomputable def TriData.monE {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (K : Fin T.m →₀ ℕ) : EnvAlg g :=
  ((List.finRange T.m).map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ K p)).prod

lemma list_finRange_add (a b : ℕ) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_finRange]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp [hia])]
      ext; simp
    · rw [List.getElem_append_right (by simp; omega)]
      ext; simp; omega

lemma TriData.pbwMon_factor {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) :
    pbwMon T.triBasis M =
      T.monF (T.partF M) *
        cartanToEnv g h (pbwMon T.bH (T.partH M)) *
        T.monE (T.partE M) := by
  unfold pbwMon
  rw [list_finRange_add (T.m + T.r) T.m, list_finRange_add T.m T.r,
    List.map_append, List.map_map, List.map_append,
    List.prod_append, List.prod_append, List.map_map, List.map_map, List.map_map]
  congr 1
  · congr 1
    · unfold monF
      congr 1; apply List.map_congr_left; intro p _
      have he : Fin.castAdd T.m (Fin.castAdd T.r p) = T.idxF p := by ext; rfl
      simp [Function.comp, he, T.triBasis_apply, T.triVec_idxF, partF]
    · rw [map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left; intro q _
      have he : Fin.castAdd T.m (Fin.natAdd T.m q) = T.idxH q := by ext; rfl
      have hcart : cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) =
          UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      simp only [Function.comp_apply, he, T.triBasis_apply, T.triVec_idxH, map_pow, hcart]; rfl
  · unfold monE
    congr 1; apply List.map_congr_left; intro p _
    have he : Fin.natAdd (T.m + T.r) p = T.idxE p := by ext; rfl
    simp [Function.comp, he, T.triBasis_apply, T.triVec_idxE, partE]

lemma TriData.monF_zero {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    T.monF 0 = 1 := by
  have h1 := T.pbwMon_factor 0
  have hpF : T.partF 0 = 0 := by ext p; simp [partF]
  have hpH : T.partH 0 = 0 := by ext q; simp [partH]
  have hpE : T.partE 0 = 0 := by ext p; simp [partE]
  unfold monF
  have hl : ∀ l : List (Fin T.m),
      (l.map (fun _ : Fin T.m => (1 : EnvAlg g))).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => rw [List.map_cons, List.prod_cons, one_mul, ih]
  simpa only [Finsupp.coe_zero, Pi.zero_apply, pow_zero] using hl (List.finRange T.m)

lemma TriData.monE_zero {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    T.monE 0 = 1 := by
  unfold monE
  have hl : ∀ l : List (Fin T.m),
      (l.map (fun _ : Fin T.m => (1 : EnvAlg g))).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => rw [List.map_cons, List.prod_cons, one_mul, ih]
  simpa only [Finsupp.coe_zero, Pi.zero_apply, pow_zero] using hl (List.finRange T.m)

/-- Basis of `negNilSubalg B hΨ` formed by `F_0..F_{m-1}`, proving `x * monF I ∈ span_{I'≠0}`. -/
lemma TriData.neg_mul_monF_mem {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {x : g} (hx : x ∈ negRootSubspace g h Ψ) (I : Fin T.m →₀ ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ x * T.monF I ∈
      Submodule.span ℂ {u : EnvAlg g | ∃ I' : Fin T.m →₀ ℕ, I' ≠ 0 ∧ u = T.monF I'} := by
  let N := negNilSubalg B hΨ
  have hFmem : ∀ p : Fin T.m, T.F p ∈ N := fun p => by
    change T.F p ∈ negRootSubspace g h Ψ
    rw [T.negRootSubspace_eq_span hΨ]
    exact Submodule.subset_span ⟨p, rfl⟩
  let fVec : Fin T.m → N := fun p => ⟨T.F p, hFmem p⟩
  have hli : LinearIndependent ℂ fVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcg : ∑ p : Fin T.m, c p • T.triBasis (T.idxF p) = 0 := by
      have := congrArg (fun z : N => (z : g)) hc
      simpa [fVec, AddSubmonoidClass.coe_finsetSum, T.triBasis_apply, T.triVec_idxF] using this
    have hinj : Function.Injective T.idxF := fun a b h1 =>
      Fin.ext (by simpa [idxF] using congrArg Fin.val h1)
    exact Fintype.linearIndependent_iff.mp
      (T.triBasis.linearIndependent.comp T.idxF hinj) c hcg
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fVec) := by
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span ℂ (Set.range T.F) := by
      rwa [← T.negRootSubspace_eq_span hΨ]
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy' with ⟨c, rfl⟩
    have heq : (⟨∑ p : Fin T.m, c p • T.F p, hy⟩ : N) = ∑ p : Fin T.m, c p • fVec p := by
      apply Subtype.ext; simp [fVec, AddSubmonoidClass.coe_finsetSum]
    rw [heq]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let bN : Module.Basis (Fin T.m) ℂ N := Module.Basis.mk hli hsp
  have hbN : ∀ p : Fin T.m, (bN p : g) = T.F p := fun p => by
    simp [bN, fVec]
  let _ : LieRing (EnvAlg g) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (EnvAlg g) := LieAlgebra.ofAssociativeAlgebra
  let toEnv : UniversalEnvelopingAlgebra ℂ N →ₐ[ℂ] EnvAlg g :=
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp N.incl)
  have htoEnv_mon : ∀ I' : Fin T.m →₀ ℕ, toEnv (pbwMon bN I') = T.monF I' := by
    intro I'
    unfold pbwMon monF
    rw [map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left; intro p _
    have hi : toEnv (UniversalEnvelopingAlgebra.ι ℂ (bN p)) =
        UniversalEnvelopingAlgebra.ι ℂ (T.F p) := by
      change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; simp [hbN p]
    simp only [Function.comp_apply, map_pow, hi]
  let xN : N := ⟨x, hx⟩
  let uN : UniversalEnvelopingAlgebra ℂ N := UniversalEnvelopingAlgebra.ι ℂ xN * pbwMon bN I
  have huN_to : toEnv uN = UniversalEnvelopingAlgebra.ι ℂ x * T.monF I := by
    simp only [uN, map_mul, htoEnv_mon]
    congr 1
    change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  let eps : UniversalEnvelopingAlgebra ℂ N →ₐ[ℂ] ℂ :=
    let _ : LieRing ℂ := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
    UniversalEnvelopingAlgebra.lift ℂ 0
  have heps_mon : ∀ I' : Fin T.m →₀ ℕ, eps (pbwMon bN I') = if I' = 0 then 1 else 0 := by
    intro I'
    by_cases h0 : I' = 0
    · subst h0; rw [pbwMon_zero, map_one, if_pos rfl]
    · rw [if_neg h0]
      have hex : ∃ p : Fin T.m, I' p ≠ 0 := by
        by_contra! hall; exact h0 (Finsupp.ext hall)
      rcases hex with ⟨p, hp⟩
      unfold pbwMon
      rw [map_list_prod]
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨_, List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, ?_⟩
      have hi : eps (UniversalEnvelopingAlgebra.ι ℂ (bN p)) = 0 := by
        change (UniversalEnvelopingAlgebra.lift ℂ 0) _ = 0
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [map_pow, hi, zero_pow hp]
  have heps_uN : eps uN = 0 := by
    simp only [uN, map_mul]
    have hi : eps (UniversalEnvelopingAlgebra.ι ℂ xN) = 0 := by
      change (UniversalEnvelopingAlgebra.lift ℂ 0) _ = 0
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    rw [hi, zero_mul]
  have hrepr := (pbwBasis bN).linearCombination_repr uN
  have hc0 : (pbwBasis bN).repr uN 0 = 0 := by
    have h1 := congrArg eps hrepr
    rw [heps_uN, Finsupp.linearCombination_apply, map_finsuppSum] at h1
    simp only [map_smul, pbwBasis_apply, heps_mon, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    by_cases hmem : (0 : Fin T.m →₀ ℕ) ∈ ((pbwBasis bN).repr uN).support
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum, hmem] using h1
    · exact Finsupp.notMem_support_iff.mp hmem
  rw [← huN_to, ← hrepr, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  by_cases h0 : I' = 0
  · subst h0; simp [hc0]
  · rw [map_smul, pbwBasis_apply, htoEnv_mon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I', h0, rfl⟩)

/-- Symmetric lemma for `n⁺`: `monE K * ι y ∈ span_{K'≠0} monE K'` for `y ∈ posRootSubspace`. -/
lemma TriData.monE_mul_pos_mem {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (K : Fin T.m →₀ ℕ) {y : g} (hy : y ∈ posRootSubspace g h Ψ) :
    T.monE K * UniversalEnvelopingAlgebra.ι ℂ y ∈
      Submodule.span ℂ {u : EnvAlg g | ∃ K' : Fin T.m →₀ ℕ, K' ≠ 0 ∧ u = T.monE K'} := by
  let P := posNilSubalg B hΨ
  have hEmem : ∀ p : Fin T.m, T.E p ∈ P := fun p => by
    change T.E p ∈ posRootSubspace g h Ψ
    rw [T.posRootSubspace_eq_span hΨ]
    exact Submodule.subset_span ⟨p, rfl⟩
  let eVec : Fin T.m → P := fun p => ⟨T.E p, hEmem p⟩
  have hli : LinearIndependent ℂ eVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcg : ∑ p : Fin T.m, c p • T.triBasis (T.idxE p) = 0 := by
      have := congrArg (fun z : P => (z : g)) hc
      simpa [eVec, AddSubmonoidClass.coe_finsetSum, T.triBasis_apply, T.triVec_idxE] using this
    have hinj : Function.Injective T.idxE := fun a b h1 =>
      Fin.ext (by simpa [idxE] using congrArg Fin.val h1)
    exact Fintype.linearIndependent_iff.mp (T.triBasis.linearIndependent.comp T.idxE hinj) c hcg
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range eVec) := by
    rintro ⟨z, hz⟩ _
    have hz' : z ∈ Submodule.span ℂ (Set.range T.E) := by
      rwa [← T.posRootSubspace_eq_span hΨ]
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz' with ⟨c, rfl⟩
    have heq : (⟨∑ p : Fin T.m, c p • T.E p, hz⟩ : P) = ∑ p : Fin T.m, c p • eVec p := by
      apply Subtype.ext; simp [eVec, AddSubmonoidClass.coe_finsetSum]
    rw [heq]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let bP : Module.Basis (Fin T.m) ℂ P := Module.Basis.mk hli hsp
  have hbP : ∀ p : Fin T.m, (bP p : g) = T.E p := fun p => by simp [bP, eVec]
  let _ : LieRing (EnvAlg g) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (EnvAlg g) := LieAlgebra.ofAssociativeAlgebra
  let toEnv : UniversalEnvelopingAlgebra ℂ P →ₐ[ℂ] EnvAlg g :=
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp P.incl)
  have htoEnv_mon : ∀ K' : Fin T.m →₀ ℕ, toEnv (pbwMon bP K') = T.monE K' := by
    intro K'
    unfold pbwMon monE
    rw [map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left; intro p _
    have hi : toEnv (UniversalEnvelopingAlgebra.ι ℂ (bP p)) =
        UniversalEnvelopingAlgebra.ι ℂ (T.E p) := by
      change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; simp [hbP p]
    simp only [Function.comp_apply, map_pow, hi]
  let yP : P := ⟨y, hy⟩
  let uP : UniversalEnvelopingAlgebra ℂ P := pbwMon bP K * UniversalEnvelopingAlgebra.ι ℂ yP
  have huP_to : toEnv uP = T.monE K * UniversalEnvelopingAlgebra.ι ℂ y := by
    simp only [uP, map_mul, htoEnv_mon]
    congr 1
    change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  let eps : UniversalEnvelopingAlgebra ℂ P →ₐ[ℂ] ℂ :=
    let _ : LieRing ℂ := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
    UniversalEnvelopingAlgebra.lift ℂ 0
  have heps_mon : ∀ K' : Fin T.m →₀ ℕ, eps (pbwMon bP K') = if K' = 0 then 1 else 0 := by
    intro K'
    by_cases h0 : K' = 0
    · subst h0; rw [pbwMon_zero, map_one, if_pos rfl]
    · rw [if_neg h0]
      have hex : ∃ p : Fin T.m, K' p ≠ 0 := by
        by_contra! hall; exact h0 (Finsupp.ext hall)
      rcases hex with ⟨p, hp⟩
      unfold pbwMon
      rw [map_list_prod]
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨_, List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, ?_⟩
      have hi : eps (UniversalEnvelopingAlgebra.ι ℂ (bP p)) = 0 := by
        change (UniversalEnvelopingAlgebra.lift ℂ 0) _ = 0
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [map_pow, hi, zero_pow hp]
  have heps_uP : eps uP = 0 := by
    simp only [uP, map_mul]
    have hi : eps (UniversalEnvelopingAlgebra.ι ℂ yP) = 0 := by
      change (UniversalEnvelopingAlgebra.lift ℂ 0) _ = 0
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    rw [hi, mul_zero]
  have hrepr := (pbwBasis bP).linearCombination_repr uP
  have hc0 : (pbwBasis bP).repr uP 0 = 0 := by
    have h1 := congrArg eps hrepr
    rw [heps_uP, Finsupp.linearCombination_apply, map_finsuppSum] at h1
    simp only [map_smul, pbwBasis_apply, heps_mon, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    by_cases hmem : (0 : Fin T.m →₀ ℕ) ∈ ((pbwBasis bP).repr uP).support
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum, hmem] using h1
    · exact Finsupp.notMem_support_iff.mp hmem
  rw [← huP_to, ← hrepr, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun K' hK' => ?_
  by_cases h0 : K' = 0
  · subst h0; simp [hc0]
  · rw [map_smul, pbwBasis_apply, htoEnv_mon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K', h0, rfl⟩)

/-- Linear Harish-Chandra projection `U(g) →ₗ[ℂ] U(h)` defined on the triangular PBW basis. -/
noncomputable def TriData.hcProj {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    EnvAlg g →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ h :=
  (pbwBasis T.triBasis).constr ℂ fun M =>
    if T.partF M = 0 ∧ T.partE M = 0 then pbwMon T.bH (T.partH M) else 0

lemma TriData.hcProj_pbwMon {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) :
    T.hcProj (pbwMon T.triBasis M) =
      if T.partF M = 0 ∧ T.partE M = 0 then pbwMon T.bH (T.partH M) else 0 := by
  rw [← pbwBasis_apply]
  exact (pbwBasis T.triBasis).constr_basis ℂ _ M

lemma TriData.pbwMon_mem_hcKernel {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (M : Fin (T.m + T.r + T.m) →₀ ℕ) (hne : ¬ (T.partF M = 0 ∧ T.partE M = 0)) :
    pbwMon T.triBasis M ∈ hcKernel g h Ψ := by
  rw [T.pbwMon_factor M]
  by_cases hF : T.partF M ≠ 0
  · have hex : ∃ p : Fin T.m, T.partF M p ≠ 0 := by
      by_contra! hall; exact hF (Finsupp.ext hall)
    let S := (T.partF M).support
    have hSne : S.Nonempty := by
      rcases hex with ⟨p, hp⟩; exact ⟨p, Finsupp.mem_support_iff.mpr hp⟩
    let p₀ := S.min' hSne
    have hp₀ : T.partF M p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem S hSne)
    have hmin : ∀ p : Fin T.m, p < p₀ → T.partF M p = 0 := fun p hp =>
      by_contra fun h1 => not_lt_of_ge (Finset.min'_le S p (Finsupp.mem_support_iff.mpr h1)) hp
    have hsplit : ∃ u : EnvAlg g,
        T.monF (T.partF M) = UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) * u := by
      let I' := mSub1 (T.partF M) p₀
      have hle : mLe p₀ I' := by
        intro p hp
        by_cases hpp : p = p₀
        · exact hpp.symm.le
        · simp [I', mSub1, hpp] at hp
          exact not_lt.mp fun hlt => hp (hmin p hlt)
      have haux : ∀ l : List (Fin T.m), l.Pairwise (· < ·) → p₀ ∈ l →
          (∀ p ∈ l, p < p₀ → T.partF M p = 0) →
          ∃ u, (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^ T.partF M p)).prod =
            UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) * u := by
        intro l hpw hmem hz
        induction l with
        | nil => cases hmem
        | cons a l ih =>
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
            refine ⟨UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) ^ k *
              (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^ T.partF M p)).prod, ?_⟩
            simp [hk, pow_succ', mul_assoc]
          · have ha0 : T.partF M a = 0 := hz a List.mem_cons_self (hpw.1 p₀ hmem')
            simp only [List.map_cons, List.prod_cons, ha0, pow_zero, one_mul]
            exact ih hpw.2 hmem' (fun p hp hlt => hz p (List.mem_cons_of_mem a hp) hlt)
      exact haux (List.finRange T.m) (List.pairwise_lt_finRange T.m) (List.mem_finRange p₀)
        (fun p _ hlt => hmin p hlt)
    rcases hsplit with ⟨u, hu⟩
    rw [hu, mul_assoc, mul_assoc]
    apply Submodule.subset_span
    left
    refine ⟨T.F p₀, ?_, _, rfl⟩
    rw [T.negRootSubspace_eq_span hΨ]
    exact Submodule.subset_span ⟨p₀, rfl⟩
  · push Not at hF
    have hE : T.partE M ≠ 0 := fun hE0 => hne ⟨hF, hE0⟩
    have hex : ∃ p : Fin T.m, T.partE M p ≠ 0 := by
      by_contra! hall; exact hE (Finsupp.ext hall)
    let S := (T.partE M).support
    have hSne : S.Nonempty := by
      rcases hex with ⟨p, hp⟩; exact ⟨p, Finsupp.mem_support_iff.mpr hp⟩
    let p₀ := S.max' hSne
    have hp₀ : T.partE M p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem S hSne)
    have hmax : ∀ p : Fin T.m, p₀ < p → T.partE M p = 0 := fun p hp =>
      by_contra fun h1 => not_lt_of_ge (Finset.le_max' S p (Finsupp.mem_support_iff.mpr h1)) hp
    have hsplit : ∃ u : EnvAlg g,
        T.monE (T.partE M) = u * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := by
      have haux : ∀ l : List (Fin T.m), l.Pairwise (· < ·) → p₀ ∈ l →
          (∀ p ∈ l, p₀ < p → T.partE M p = 0) →
          ∃ u, (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod =
            u * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := by
        intro l hpw hmem hz
        induction l with
        | nil => cases hmem
        | cons a l ih =>
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have htail : (l.map (fun p =>
                UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod = 1 := by
              have h1 : l.map (fun p =>
                  UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p) =
                  l.map (fun _ => (1 : EnvAlg g)) :=
                List.map_congr_left fun p hp => by simp [hz p (List.mem_cons_of_mem p₀ hp) (hpw.1 p hp)]
              have hones : ∀ l' : List (Fin T.m),
                  (l'.map (fun _ : Fin T.m => (1 : EnvAlg g))).prod = 1 := fun l' => by
                induction l' with
                | nil => rfl
                | cons _ _ ihl => rw [List.map_cons, List.prod_cons, one_mul, ihl]
              rw [h1, hones]
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
            refine ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) ^ k, ?_⟩
            rw [List.map_cons, List.prod_cons, htail, mul_one, hk, pow_succ]
          · rcases ih hpw.2 hmem' (fun p hp hlt => hz p (List.mem_cons_of_mem a hp) hlt) with ⟨u, hu⟩
            refine ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E a) ^ T.partE M a * u, ?_⟩
            rw [List.map_cons, List.prod_cons, hu, mul_assoc]
      exact haux (List.finRange T.m) (List.pairwise_lt_finRange T.m) (List.mem_finRange p₀)
        (fun p _ hlt => hmax p hlt)
    rcases hsplit with ⟨u, hu⟩
    change _ * T.monE (T.partE M) ∈ _
    rw [hu, ← mul_assoc]
    apply Submodule.subset_span
    right
    refine ⟨_, T.E p₀, ?_, rfl⟩
    rw [T.posRootSubspace_eq_span hΨ]
    exact Submodule.subset_span ⟨p₀, rfl⟩

lemma TriData.sub_cartanToEnv_hcProj_mem {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (u : EnvAlg g) :
    u - cartanToEnv g h (T.hcProj u) ∈ hcKernel g h Ψ := by
  have hrep := (pbwBasis T.triBasis).linearCombination_repr u
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
  rw [← hrep, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun M _ => ?_
  simp only [map_smul, ← smul_sub, pbwBasis_apply, T.hcProj_pbwMon]
  refine Submodule.smul_mem _ _ ?_
  by_cases h0 : T.partF M = 0 ∧ T.partE M = 0
  · rw [if_pos h0, T.pbwMon_factor, h0.1, h0.2, T.monF_zero, T.monE_zero, one_mul, mul_one,
      sub_self]
    exact Submodule.zero_mem _
  · rw [if_neg h0, map_zero, sub_zero]
    exact T.pbwMon_mem_hcKernel hΨ M h0

lemma TriData.hcProj_eq_zero_of_mem_hcKernel {B : (IsKilling.rootSystem h).Base}
    (T : TriData g h B) {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {u : EnvAlg g} (hu : u ∈ hcKernel g h Ψ) : T.hcProj u = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hu
  rintro _ (⟨x, hx, v, rfl⟩ | ⟨v, y, hy, rfl⟩)
  · rw [← (pbwBasis T.triBasis).linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun M _ => ?_
    rw [mul_smul_comm, map_smul, pbwBasis_apply, T.pbwMon_factor, ← mul_assoc, ← mul_assoc]
    have hmem := T.neg_mul_monF_mem hΨ hx (T.partF M)
    suffices hkill : ∀ w ∈ Submodule.span ℂ
        {z : EnvAlg g | ∃ I' : Fin T.m →₀ ℕ, I' ≠ 0 ∧ z = T.monF I'},
        T.hcProj (w * cartanToEnv g h (pbwMon T.bH (T.partH M)) * T.monE (T.partE M)) = 0 by
      rw [hkill _ hmem, smul_zero]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [add_mul, ha, hb])
      (fun c a _ ha => by rw [smul_mul_assoc, smul_mul_assoc, map_smul, ha, smul_zero]) hw
    rintro _ ⟨I', hI', rfl⟩
    let M' := T.joinIdx I' (T.partH M) (T.partE M)
    have hfac : T.monF I' * cartanToEnv g h (pbwMon T.bH (T.partH M)) * T.monE (T.partE M) =
        pbwMon T.triBasis M' := by
      rw [T.pbwMon_factor M', T.partF_join, T.partH_join, T.partE_join]
    rw [hfac, T.hcProj_pbwMon, if_neg]
    intro h0; exact hI' (by simpa [M', T.partF_join] using h0.1)
  · rw [← (pbwBasis T.triBasis).linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun M _ => ?_
    rw [smul_mul_assoc, map_smul, pbwBasis_apply, T.pbwMon_factor, mul_assoc]
    have hmem := T.monE_mul_pos_mem hΨ (T.partE M) hy
    suffices hkill : ∀ w ∈ Submodule.span ℂ
        {z : EnvAlg g | ∃ K' : Fin T.m →₀ ℕ, K' ≠ 0 ∧ z = T.monE K'},
        T.hcProj (T.monF (T.partF M) * cartanToEnv g h (pbwMon T.bH (T.partH M)) * w) = 0 by
      have hkill' := hkill _ hmem
      rw [hkill', smul_zero]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [mul_add, ha, hb])
      (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hw
    rintro _ ⟨K', hK', rfl⟩
    let M' := T.joinIdx (T.partF M) (T.partH M) K'
    have hfac : T.monF (T.partF M) * cartanToEnv g h (pbwMon T.bH (T.partH M)) * T.monE K' =
        pbwMon T.triBasis M' := by
      rw [T.pbwMon_factor M', T.partF_join, T.partH_join, T.partE_join]
    rw [hfac, T.hcProj_pbwMon, if_neg]
    intro h0; exact hK' (by simpa [M', T.partE_join] using h0.2)

lemma TriData.hcProj_cartanToEnv {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (p : UniversalEnvelopingAlgebra ℂ h) :
    T.hcProj (cartanToEnv g h p) = p := by
  rw [← (pbwBasis T.bH).linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, map_smul, pbwBasis_apply]
  congr 1
  let M := T.joinIdx 0 J 0
  have hfac : cartanToEnv g h (pbwMon T.bH J) = pbwMon T.triBasis M := by
    rw [T.pbwMon_factor M, T.partF_join, T.partH_join, T.partE_join,
      T.monF_zero, T.monE_zero, one_mul, mul_one]
  rw [hfac, T.hcProj_pbwMon, if_pos ⟨T.partF_join 0 J 0, T.partE_join 0 J 0⟩, T.partH_join]

lemma TriData.harishChandraChar_eq {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (lam : Module.Dual ℂ h) (D : EnvCenter g) :
    harishChandraChar g h Ψ lam D =
      evalWeight g h (lam - halfSumPosRoots g h Ψ) (T.hcProj D.1) := by
  have hex : ∃ p : UniversalEnvelopingAlgebra ℂ h,
      D.1 - cartanToEnv g h p ∈ hcKernel g h Ψ :=
    ⟨T.hcProj D.1, T.sub_cartanToEnv_hcProj_mem hΨ D.1⟩
  unfold harishChandraChar
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hdiff : cartanToEnv g h (T.hcProj D.1 - Classical.choose hex) ∈ hcKernel g h Ψ := by
    have h1 := Submodule.sub_mem _ hspec (T.sub_cartanToEnv_hcProj_mem hΨ D.1)
    have heq : D.1 - cartanToEnv g h (Classical.choose hex) -
        (D.1 - cartanToEnv g h (T.hcProj D.1)) =
        cartanToEnv g h (T.hcProj D.1 - Classical.choose hex) := by
      rw [map_sub]; abel
    rwa [heq] at h1
  have h0 := T.hcProj_eq_zero_of_mem_hcKernel hΨ hdiff
  rw [T.hcProj_cartanToEnv] at h0
  have hpeq : Classical.choose hex = T.hcProj D.1 := (sub_eq_zero.mp h0).symm
  rw [hpeq]

/-- Adjoint action of `x ∈ h` on `U(g)`: `[ι x, u]`. -/
lemma ad_cartan_pbwMon {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (x : h) (M : Fin (T.m + T.r + T.m) →₀ ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ (x : g) * pbwMon T.triBasis M -
      pbwMon T.triBasis M * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
    (∑ p : Fin T.m, ((T.partE M p : ℂ) - (T.partF M p : ℂ)) * (T.posRoot p).1.1 x) •
      pbwMon T.triBasis M := by
  have hcomm_single : ∀ (z : g) (c : ℂ), ⁅(x : g), z⁆ = c • z →
      ∀ k : ℕ, UniversalEnvelopingAlgebra.ι ℂ (x : g) * UniversalEnvelopingAlgebra.ι ℂ z ^ k -
        UniversalEnvelopingAlgebra.ι ℂ z ^ k * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
      ((k : ℂ) * c) • UniversalEnvelopingAlgebra.ι ℂ z ^ k := by
    intro z c hz k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : UniversalEnvelopingAlgebra.ι ℂ (x : g) * UniversalEnvelopingAlgebra.ι ℂ z -
          UniversalEnvelopingAlgebra.ι ℂ z * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
          c • UniversalEnvelopingAlgebra.ι ℂ z := by
        rw [iota_lie_eq, hz, map_smul]; abel
      have hsplit : UniversalEnvelopingAlgebra.ι ℂ (x : g) *
            (UniversalEnvelopingAlgebra.ι ℂ z ^ k * UniversalEnvelopingAlgebra.ι ℂ z) -
          (UniversalEnvelopingAlgebra.ι ℂ z ^ k * UniversalEnvelopingAlgebra.ι ℂ z) *
            UniversalEnvelopingAlgebra.ι ℂ (x : g) =
          (UniversalEnvelopingAlgebra.ι ℂ (x : g) * UniversalEnvelopingAlgebra.ι ℂ z ^ k -
            UniversalEnvelopingAlgebra.ι ℂ z ^ k * UniversalEnvelopingAlgebra.ι ℂ (x : g)) *
            UniversalEnvelopingAlgebra.ι ℂ z +
          UniversalEnvelopingAlgebra.ι ℂ z ^ k *
            (UniversalEnvelopingAlgebra.ι ℂ (x : g) * UniversalEnvelopingAlgebra.ι ℂ z -
              UniversalEnvelopingAlgebra.ι ℂ z * UniversalEnvelopingAlgebra.ι ℂ (x : g)) := by
        noncomm_ring
      rw [pow_succ, hsplit, ih, h1, smul_mul_assoc, mul_smul_comm, ← add_smul, Nat.cast_add,
        Nat.cast_one]
      congr 1; ring
  have hcomm_list : ∀ (l : List (Fin (T.m + T.r + T.m))),
      UniversalEnvelopingAlgebra.ι ℂ (x : g) *
        (l.map (fun idx => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis idx) ^ M idx)).prod -
      (l.map (fun idx => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis idx) ^ M idx)).prod *
        UniversalEnvelopingAlgebra.ι ℂ (x : g) =
      (l.map (fun idx => (M idx : ℂ) * T.triWt idx x)).sum •
        (l.map (fun idx => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis idx) ^ M idx)).prod := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      set u := UniversalEnvelopingAlgebra.ι ℂ (T.triBasis a) ^ M a
      set v := (l.map (fun idx => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis idx) ^ M idx)).prod
      have ha := hcomm_single (T.triBasis a) (T.triWt a x)
        (by rw [T.triBasis_apply]; exact IsKilling.lie_eq_smul_of_mem_rootSpace (T.triVec_mem_wt a) x)
        (M a)
      have hsp : UniversalEnvelopingAlgebra.ι ℂ (x : g) * (u * v) - (u * v) *
            UniversalEnvelopingAlgebra.ι ℂ (x : g) =
          (UniversalEnvelopingAlgebra.ι ℂ (x : g) * u -
            u * UniversalEnvelopingAlgebra.ι ℂ (x : g)) * v +
          u * (UniversalEnvelopingAlgebra.ι ℂ (x : g) * v -
            v * UniversalEnvelopingAlgebra.ι ℂ (x : g)) := by
        noncomm_ring
      rw [hsp, ha, ih, smul_mul_assoc, mul_smul_comm, ← add_smul]
  rw [pbwMon, hcomm_list]
  congr 1
  rw [list_finRange_add (T.m + T.r) T.m, list_finRange_add T.m T.r]
  simp only [List.map_append, List.map_map, List.sum_append]
  have hsF : ((List.finRange T.m).map
      ((fun idx => (M idx : ℂ) * T.triWt idx x) ∘ Fin.castAdd T.m ∘ Fin.castAdd T.r)).sum =
      ∑ p : Fin T.m, -((T.partF M p : ℂ) * (T.posRoot p).1.1 x) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : Fin.castAdd T.m (Fin.castAdd T.r p) = T.idxF p := by ext; rfl
    simp [Function.comp, he, TriData.triWt, TriData.idxF, TriData.partF]
  have hsH : ((List.finRange T.r).map
      ((fun idx => (M idx : ℂ) * T.triWt idx x) ∘ Fin.castAdd T.m ∘ Fin.natAdd T.m)).sum = 0 := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_eq_zero fun q _ => ?_
    have he : Fin.castAdd T.m (Fin.natAdd T.m q) = T.idxH q := by ext; rfl
    have h1 : ¬ (T.m + q.1 < T.m) := by omega
    have h2 : T.m + q.1 < T.m + T.r := by omega
    simp [Function.comp, he, TriData.triWt, TriData.idxH]
  have hsE : ((List.finRange T.m).map
      ((fun idx => (M idx : ℂ) * T.triWt idx x) ∘ Fin.natAdd (T.m + T.r))).sum =
      ∑ p : Fin T.m, (T.partE M p : ℂ) * (T.posRoot p).1.1 x := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : Fin.natAdd (T.m + T.r) p = T.idxE p := by ext; rfl
    have h1 : ¬ (T.m + T.r + p.1 < T.m) := by omega
    have h2 : ¬ (T.m + T.r + p.1 < T.m + T.r) := by omega
    have hsub : T.m + T.r + p.1 - (T.m + T.r) = p.1 := by omega
    simp [Function.comp, he, TriData.triWt, TriData.idxE, h1, TriData.partE]
  rw [hsF, hsH, hsE, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Central elements act on any highest-weight vector of weight `μ` by `evalWeight μ (hcProj D)`. -/
lemma TriData.center_sub_hcProj_in_right_pos {B : (IsKilling.rootSystem h).Base}
    (T : TriData g h B) {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (D : EnvCenter g) :
    D.1 - cartanToEnv g h (T.hcProj D.1) ∈
      Submodule.span ℂ
        {u : EnvAlg g | ∃ v : EnvAlg g, ∃ y ∈ posRootSubspace g h Ψ,
          u = v * UniversalEnvelopingAlgebra.ι ℂ y} := by
  have hwt0 : ∀ M ∈ ((pbwBasis T.triBasis).repr D.1).support,
      T.partE M = 0 → T.partF M = 0 := by
    intro M hM hE0
    have hcomm : ∀ x : h,
        UniversalEnvelopingAlgebra.ι ℂ (x : g) * D.1 -
          D.1 * UniversalEnvelopingAlgebra.ι ℂ (x : g) = 0 := fun x =>
      sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp D.2 (UniversalEnvelopingAlgebra.ι ℂ (x : g)))
    have hfunc : ∀ x : h,
        ∑ p : Fin T.m, ((T.partE M p : ℂ) - (T.partF M p : ℂ)) * (T.posRoot p).1.1 x = 0 := by
      intro x
      have h1 := hcomm x
      have hrep := (pbwBasis T.triBasis).linearCombination_repr D.1
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
      rw [← hrep, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at h1
      have h1' : ∑ N ∈ ((pbwBasis T.triBasis).repr D.1).support,
          ((pbwBasis T.triBasis).repr D.1 N *
            (∑ p : Fin T.m, ((T.partE N p : ℂ) - (T.partF N p : ℂ)) * (T.posRoot p).1.1 x)) •
            pbwBasis T.triBasis N = 0 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, pbwBasis_apply, ad_cartan_pbwMon, smul_smul]
      have hli := linearIndependent_iff'.mp (pbwBasis T.triBasis).linearIndependent
        ((pbwBasis T.triBasis).repr D.1).support _ h1' M hM
      exact (mul_eq_zero.mp hli).resolve_left (Finsupp.mem_support_iff.mp hM)
    have hroot0 : ∑ p : Fin T.m, (T.partF M p : ℂ) • ((T.posRoot p).1.1 : Module.Dual ℂ h) = 0 := by
      ext x
      have hx := hfunc x
      simp only [hE0, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_sub, neg_mul,
        Finset.sum_neg_distrib, neg_eq_zero] at hx
      simpa using hx
    have hsum_pos : ∀ p : Fin T.m, ∃ c : B.support → ℕ,
        (0 < ∑ j : B.support, c j) ∧
        ((T.posRoot p).1.1 : Module.Dual ℂ h) =
          ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
      intro p
      rcases B.exists_root_eq_sum_nat_or_neg (T.posRoot p).1 with ⟨a, _, ha | ha⟩
      · refine ⟨fun j => a j.1, ?_, ?_⟩
        · have hht : B.height (T.posRoot p).1 = ∑ j ∈ B.support, (a j : ℤ) := by
            have heq : (IsKilling.rootSystem h).root (T.posRoot p).1 =
                ∑ j ∈ B.support, (a j : ℤ) • (IsKilling.rootSystem h).root j := by
              simpa using ha
            exact B.height_eq_sum heq
          have hpos : 0 < B.height (T.posRoot p).1 := (T.posRoot p).2
          rw [hht, ← Finset.sum_attach (s := B.support)] at hpos
          have : (0 : ℤ) < ((∑ j : B.support, a j.1 : ℕ) : ℤ) := by simpa using hpos
          exact_mod_cast this
        · have h1 : (IsKilling.rootSystem h).root (T.posRoot p).1 =
              ∑ j ∈ B.support, a j • (j.1 : Module.Dual ℂ h) := ha
          rw [← Finset.sum_attach (s := B.support)] at h1
          simpa [Nat.cast_smul_eq_nsmul] using h1
      · exfalso
        have heq : (IsKilling.rootSystem h).root (T.posRoot p).1 =
            ∑ j ∈ B.support, (-(a j : ℤ)) • (IsKilling.rootSystem h).root j := by
          rw [ha, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp
        have hht : B.height (T.posRoot p).1 ≤ 0 := by
          rw [B.height_eq_sum heq]; exact Finset.sum_nonpos fun _ _ => by omega
        have : 0 < B.height (T.posRoot p).1 := (T.posRoot p).2
        omega
    choose cf hcf_pos hcf_eq using hsum_pos
    have hcoeff0 : ∀ j : B.support, ∑ p : Fin T.m, T.partF M p * cf p j = 0 := by
      have h0 : ∑ j : B.support,
          ((∑ p : Fin T.m, T.partF M p * cf p j : ℕ) : ℂ) • B.toWeightBasis j = 0 := by
        simp_rw [hcf_eq, Finset.smul_sum, smul_smul] at hroot0
        rw [Finset.sum_comm] at hroot0
        rw [← hroot0]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [B.toWeightBasis_apply, ← Finset.sum_smul, Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun p _ => Nat.cast_mul _ _
      intro j
      exact Nat.cast_eq_zero.mp
        (Fintype.linearIndependent_iff.mp B.toWeightBasis.linearIndependent _ h0 j)
    have htot : ∑ p : Fin T.m, T.partF M p * (∑ j : B.support, cf p j) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => hcoeff0 j
    ext p
    have hterm : T.partF M p * (∑ j : B.support, cf p j) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p)).trans htot.le)
    exact (Nat.mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hcf_pos p))
  have hrepD := (pbwBasis T.triBasis).linearCombination_repr D.1
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepD
  rw [← hrepD, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun M hM => ?_
  simp only [map_smul, ← smul_sub, pbwBasis_apply, T.hcProj_pbwMon]
  refine Submodule.smul_mem _ _ ?_
  by_cases hE0 : T.partE M = 0
  · have h0 : T.partF M = 0 ∧ T.partE M = 0 := ⟨hwt0 M hM hE0, hE0⟩
    rw [if_pos h0, T.pbwMon_factor, h0.1, h0.2, T.monF_zero, T.monE_zero, one_mul, mul_one,
      sub_self]
    exact Submodule.zero_mem _
  · have h0 : ¬ (T.partF M = 0 ∧ T.partE M = 0) := fun h1 => hE0 h1.2
    rw [if_neg h0, map_zero, sub_zero, T.pbwMon_factor]
    have hex : ∃ p : Fin T.m, T.partE M p ≠ 0 := by
      by_contra! hall; exact hE0 (Finsupp.ext hall)
    let S := (T.partE M).support
    have hSne : S.Nonempty := by
      rcases hex with ⟨p, hp⟩; exact ⟨p, Finsupp.mem_support_iff.mpr hp⟩
    let p₀ := S.max' hSne
    have hp₀ : T.partE M p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem S hSne)
    have hmax : ∀ p : Fin T.m, p₀ < p → T.partE M p = 0 := fun p hp =>
      by_contra fun h1 => not_lt_of_ge (Finset.le_max' S p (Finsupp.mem_support_iff.mpr h1)) hp
    have haux : ∀ l : List (Fin T.m), l.Pairwise (· < ·) → p₀ ∈ l →
        (∀ p ∈ l, p₀ < p → T.partE M p = 0) →
        ∃ u, (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod =
          u * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := by
      intro l hpw hmem hz
      induction l with
      | nil => cases hmem
      | cons a l ih =>
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have htail : (l.map (fun p =>
              UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod = 1 := by
            have h1 : l.map (fun p =>
                UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p) =
                l.map (fun _ => (1 : EnvAlg g)) :=
              List.map_congr_left fun p hp => by
                simp [hz p (List.mem_cons_of_mem p₀ hp) (hpw.1 p hp)]
            rw [h1]
            simp
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
          exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) ^ k, by rw [List.map_cons, List.prod_cons, htail, mul_one, hk, pow_succ]⟩
        · rcases ih hpw.2 hmem' (fun p hp hlt => hz p (List.mem_cons_of_mem a hp) hlt) with ⟨u, hu⟩
          exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E a) ^ T.partE M a * u, by rw [List.map_cons, List.prod_cons, hu, mul_assoc]⟩
    rcases haux (List.finRange T.m) (List.pairwise_lt_finRange T.m) (List.mem_finRange p₀)
      (fun p _ hlt => hmax p hlt) with ⟨u, hu⟩
    have hme : T.monE (T.partE M) = u * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := hu
    rw [hme, ← mul_assoc]
    refine Submodule.subset_span ⟨_, T.E p₀, ?_, rfl⟩
    rw [T.posRootSubspace_eq_span hΨ]
    exact Submodule.subset_span ⟨p₀, rfl⟩

/-- Polynomial model of `U(h)` in the coordinates `q ↦ μ(H_q)`. -/
noncomputable def TriData.uhToPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B) :
    UniversalEnvelopingAlgebra ℂ h →ₐ[ℂ] MvPolynomial (Fin T.r) ℂ :=
  letI : LieRing (MvPolynomial (Fin T.r) ℂ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (MvPolynomial (Fin T.r) ℂ) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := T.bH.constr ℂ (fun q => MvPolynomial.X q)
      map_lie' := fun {x y} => by
        have h0 : ⁅x, y⁆ = 0 := LieModule.IsTrivial.trivial x y
        change (T.bH.constr ℂ fun q => MvPolynomial.X q) ⁅x, y⁆ = _
        rw [h0, map_zero]
        exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

lemma TriData.uhToPoly_pbwMon {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (J : Fin T.r →₀ ℕ) :
    T.uhToPoly (pbwMon T.bH J) = MvPolynomial.monomial J 1 := by
  unfold pbwMon
  rw [map_list_prod, List.map_map]
  have h1 : ∀ q : Fin T.r,
      T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) = MvPolynomial.X q := by
    intro q
    change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact T.bH.constr_basis ℂ _ q
  have hmap_eq : (List.finRange T.r).map (fun q => T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q) ^ J q)) = (List.finRange T.r).map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) ^ J q) := List.map_congr_left fun q _ => by rw [map_pow, h1 q]
  change ((List.finRange T.r).map (fun q => T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q) ^ J q))).prod = _
  rw [hmap_eq]
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
  have haux : ∀ (l : List (Fin T.r)), l.Nodup → (∀ q ∈ J.support, q ∈ l) →
      (l.map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) ^ J q)).prod =
        ∏ q ∈ J.support, (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) ^ J q := by
    intro l hnd hsub
    rw [← List.prod_toFinset _ hnd]
    symm
    refine Finset.prod_subset (fun q hq => List.mem_toFinset.mpr (hsub q hq)) ?_
    intro q _ hq
    rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
  exact haux (List.finRange T.r) (List.nodup_finRange T.r) (fun q _ => List.mem_finRange q)

lemma TriData.eval_uhToPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (mu : Module.Dual ℂ h) (p : UniversalEnvelopingAlgebra ℂ h) :
    MvPolynomial.eval (fun q => mu (T.bH q)) (T.uhToPoly p) = evalWeight g h mu p := by
  have heq : (MvPolynomial.aeval (fun q => mu (T.bH q))).comp T.uhToPoly =
      evalWeight g h mu := by
    let _ : LieRing ℂ := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
    refine (UniversalEnvelopingAlgebra.lift ℂ).symm.injective ?_
    apply LieHom.ext; intro x
    rw [← T.bH.sum_repr x]
    change (MvPolynomial.aeval (fun q => mu (T.bH q)))
        (T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (∑ q, T.bH.repr x q • T.bH q))) =
      evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (∑ q, T.bH.repr x q • T.bH q))
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
    change MvPolynomial.eval (fun q' => mu (T.bH q'))
        (T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q))) =
      evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (T.bH q))
    have h1 : T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) = MvPolynomial.X q := by
      change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact T.bH.constr_basis ℂ _ q
    have h2 : evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) = mu (T.bH q) := by
      change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    rw [h1, h2, MvPolynomial.eval_X]
  exact AlgHom.congr_fun heq p

/-- `-ρ`-shifted polynomial in `MvPolynomial (Fin T.r) ℂ` giving `χ_λ(D)` on `q ↦ λ(H_q)`. -/
noncomputable def TriData.hcPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (_hΨ : Ψ = {α | B.IsPos α}) (u : EnvAlg g) :
    MvPolynomial (Fin T.r) ℂ :=
  (MvPolynomial.aeval (fun q : Fin T.r =>
    (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) -
      MvPolynomial.C (halfSumPosRoots g h Ψ (T.bH q))))
    (T.uhToPoly (T.hcProj u))

lemma TriData.eval_hcPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (lam : Module.Dual ℂ h) (D : EnvCenter g) :
    MvPolynomial.eval (fun q => lam (T.bH q)) (T.hcPoly hΨ D.1) =
      harishChandraChar g h Ψ lam D := by
  rw [T.harishChandraChar_eq hΨ, ← T.eval_uhToPoly]
  unfold hcPoly
  set P := T.uhToPoly (T.hcProj D.1)
  let ev : MvPolynomial (Fin T.r) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun q => lam (T.bH q))
  let sh : MvPolynomial (Fin T.r) ℂ →ₐ[ℂ] MvPolynomial (Fin T.r) ℂ :=
    MvPolynomial.aeval (fun q : Fin T.r =>
      (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) -
        MvPolynomial.C (halfSumPosRoots g h Ψ (T.bH q)))
  let ev' : MvPolynomial (Fin T.r) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun q => (lam - halfSumPosRoots g h Ψ) (T.bH q))
  have hcomp : ev.comp sh = ev' := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [ev, sh, ev']
  exact AlgHom.congr_fun hcomp P

lemma totalDegree_le_of_polyDegLe {n : ℕ} {P : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hP : polyDegLe P d) : P.totalDegree ≤ d :=
  Finset.sup_le fun m hm => hP m hm

lemma polyDegLe_of_totalDegree_le {n : ℕ} {P : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : polyDegLe P d :=
  fun _ hm => (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm).trans hP

lemma polyDegLe_mul {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hP : polyDegLe P d₁) (hQ : polyDegLe Q d₂) : polyDegLe (P * Q) (d₁ + d₂) :=
  polyDegLe_of_totalDegree_le
    ((MvPolynomial.totalDegree_mul P Q).trans (add_le_add
      (totalDegree_le_of_polyDegLe hP) (totalDegree_le_of_polyDegLe hQ)))

lemma polyDegLe_shift_sub {n : ℕ} (c : Fin n → ℂ) (k : ℕ)
    {P Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous k)
    (hsub : polyDegLe (P - Q) (k - 1)) (hk : 1 ≤ k) :
    polyDegLe
      (MvPolynomial.aeval (fun q : Fin n =>
          (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (c q)) P - Q)
      (k - 1) := by
  let sh : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun q : Fin n =>
      (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (c q))
  have hsh_deg : ∀ {R : MvPolynomial (Fin n) ℂ} {d : ℕ}, polyDegLe R d → polyDegLe (sh R) d := by
    intro R d hR
    rw [R.as_sum, map_sum]
    refine polyDegLe_sum _ _ fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : polyDegLe (sh (MvPolynomial.C (R.coeff m))) 0 := by
      simp only [sh, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have h10 : polyDegLe (1 : MvPolynomial (Fin n) ℂ) 0 := by
        rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
        exact polyDegLe_monomial 0 1 (by simp [mdeg_zero])
      exact polyDegLe_smul _ h10
    have hX : ∀ q : Fin n, polyDegLe (sh (MvPolynomial.X q)) 1 := by
      intro q
      simp only [sh, MvPolynomial.aeval_X, sub_eq_add_neg]
      apply polyDegLe_add
      · change polyDegLe (MvPolynomial.monomial (Finsupp.single q 1) 1) 1
        exact polyDegLe_monomial _ _ (by simp [mdeg_single])
      · rw [← map_neg]
        change polyDegLe (MvPolynomial.monomial 0 (-c q)) 1
        exact polyDegLe_monomial _ _ (by simp [mdeg_zero])
    have hpow : ∀ (q : Fin n) (e : ℕ), polyDegLe (sh (MvPolynomial.X q) ^ e) e := by
      intro q e; induction e with
      | zero =>
        change polyDegLe (MvPolynomial.monomial 0 1) 0
        exact polyDegLe_monomial _ _ (by simp [mdeg_zero])
      | succ e ih =>
        rw [pow_succ]; exact polyDegLe_mul ih (hX q)
    have hprod : ∀ s : Finset (Fin n),
        polyDegLe (∏ q ∈ s, sh (MvPolynomial.X q ^ m q)) (∑ q ∈ s, m q) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        change polyDegLe (MvPolynomial.monomial 0 1) 0
        exact polyDegLe_monomial _ _ (by simp [mdeg_zero])
      | insert q s hqs ih =>
        rw [Finset.prod_insert hqs, Finset.sum_insert hqs, map_pow]
        exact polyDegLe_mul (hpow q (m q)) ih
    have hm1 := polyDegLe_mul hC (hprod m.support)
    rw [zero_add] at hm1
    exact polyDegLe_mono hm1 (hR m hm)
  have hsh_mon : ∀ (m : Fin n →₀ ℕ), mdeg m = k →
      polyDegLe (sh (MvPolynomial.monomial m 1) - MvPolynomial.monomial m 1) (k - 1) := by
    intro m hm
    have hstep : ∀ (s : Finset (Fin n)),
        1 ≤ ∑ q ∈ s, m q →
        polyDegLe ((∏ q ∈ s, sh (MvPolynomial.X q) ^ m q) -
          ∏ q ∈ s, (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ m q)
          ((∑ q ∈ s, m q) - 1) := by
      have h1pow : ∀ (q : Fin n) (e : ℕ), 1 ≤ e →
          polyDegLe (sh (MvPolynomial.X q) ^ e -
            (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ e) (e - 1) := by
        intro q e he
        induction e with
        | zero => omega
        | succ e ih =>
          by_cases he0 : e = 0
          · subst he0
            simp only [zero_add, pow_one, sh, MvPolynomial.aeval_X, sub_sub_cancel_left,
              ← map_neg, tsub_self]
            exact polyDegLe_monomial 0 (-c q) (by simp [mdeg_zero])
          · have hsp : sh (MvPolynomial.X q) ^ (e + 1) -
                (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ (e + 1) =
              (sh (MvPolynomial.X q) ^ e - (MvPolynomial.X q) ^ e) * sh (MvPolynomial.X q) +
              (MvPolynomial.X q) ^ e * (-MvPolynomial.C (c q)) := by
              simp only [pow_succ, sh, MvPolynomial.aeval_X]; ring
            rw [hsp, Nat.add_sub_cancel]
            apply polyDegLe_add
            · have h1 := polyDegLe_mul (ih (by omega)) (by
                have : polyDegLe (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) 1 :=
                  polyDegLe_monomial (Finsupp.single q 1) 1 (by simp [mdeg_single])
                exact hsh_deg this)
              rwa [show e - 1 + 1 = e by omega] at h1
            · have hXe : polyDegLe ((MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ e) e := by
                have : (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ e =
                    MvPolynomial.monomial (Finsupp.single q e) 1 := by
                  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_single_index (by simp)]
                rw [this]; exact polyDegLe_monomial _ _ (by simp [mdeg_single])
              have hC : polyDegLe (-MvPolynomial.C (c q) : MvPolynomial (Fin n) ℂ) 0 := by
                rw [← map_neg]; exact polyDegLe_monomial 0 (-c q) (by simp [mdeg_zero])
              simpa using polyDegLe_mul hXe hC
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert q s hqs ih =>
        rw [Finset.prod_insert hqs, Finset.prod_insert hqs, Finset.sum_insert hqs]
        intro hpos
        by_cases hmq : m q = 0
        · simp only [hmq, pow_zero, one_mul, zero_add] at hpos ⊢
          exact ih hpos
        · by_cases hs0 : ∑ a ∈ s, m a = 0
          · have hall0 : ∀ a ∈ s, m a = 0 := fun a ha =>
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hs0.le)
            have hp1 : ∏ a ∈ s, sh (MvPolynomial.X a) ^ m a = 1 :=
              Finset.prod_eq_one fun a ha => by simp [hall0 a ha]
            have hp2 : ∏ a ∈ s, (MvPolynomial.X a : MvPolynomial (Fin n) ℂ) ^ m a = 1 :=
              Finset.prod_eq_one fun a ha => by simp [hall0 a ha]
            rw [hp1, hp2, mul_one, mul_one, hs0, add_zero]
            exact h1pow q (m q) (by omega)
          · set A₁ := sh (MvPolynomial.X q) ^ m q
            set A₂ := (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ m q
            set B₁ := ∏ a ∈ s, sh (MvPolynomial.X a) ^ m a
            set B₂ := ∏ a ∈ s, (MvPolynomial.X a : MvPolynomial (Fin n) ℂ) ^ m a
            have hsp : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by ring
            rw [hsp]
            have hA₂ : polyDegLe A₂ (m q) := by
              have : A₂ = MvPolynomial.monomial (Finsupp.single q (m q)) 1 := by
                show MvPolynomial.X q ^ m q = _; rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_single_index (by simp)]
              rw [this]; exact polyDegLe_monomial _ _ (by simp [mdeg_single])
            have hB₂ : polyDegLe B₂ (∑ a ∈ s, m a) := by
              have hauxB : ∀ t : Finset (Fin n),
                  polyDegLe (∏ a ∈ t, (MvPolynomial.X a : MvPolynomial (Fin n) ℂ) ^ m a)
                    (∑ a ∈ t, m a) := by
                intro t; induction t using Finset.induction_on with
                | empty =>
                  rw [Finset.prod_empty, Finset.sum_empty, ← MvPolynomial.C_1,
                    ← MvPolynomial.monomial_zero']
                  exact polyDegLe_monomial 0 1 (by simp [mdeg_zero])
                | insert a t hat iht =>
                  rw [Finset.prod_insert hat, Finset.sum_insert hat]
                  have ha : polyDegLe ((MvPolynomial.X a : MvPolynomial (Fin n) ℂ) ^ m a) (m a) := by
                    have : (MvPolynomial.X a : MvPolynomial (Fin n) ℂ) ^ m a =
                        MvPolynomial.monomial (Finsupp.single a (m a)) 1 := by
                      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
                        Finsupp.prod_single_index (by simp)]
                    rw [this]; exact polyDegLe_monomial _ _ (by simp [mdeg_single])
                  exact polyDegLe_mul ha iht
              exact hauxB s
            have hB₁ : polyDegLe B₁ (∑ a ∈ s, m a) := by
              have : B₁ = sh B₂ := by simp [B₁, B₂, map_prod, map_pow]
              rw [this]; exact hsh_deg hB₂
            apply polyDegLe_add
            · have h1 := polyDegLe_mul (h1pow q (m q) (by omega)) hB₁
              rwa [show m q - 1 + ∑ a ∈ s, m a = m q + ∑ a ∈ s, m a - 1 by omega] at h1
            · have h1 := polyDegLe_mul hA₂ (ih (by omega))
              rwa [show m q + (∑ a ∈ s, m a - 1) = m q + ∑ a ∈ s, m a - 1 by omega] at h1
    have hmeq : MvPolynomial.monomial m (1 : ℂ) =
        ∏ q ∈ m.support, (MvPolynomial.X q : MvPolynomial (Fin n) ℂ) ^ m q := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
    have hshmeq : sh (MvPolynomial.monomial m 1) =
        ∏ q ∈ m.support, sh (MvPolynomial.X q) ^ m q := by
      rw [hmeq, map_prod]; exact Finset.prod_congr rfl fun _ _ => map_pow _ _ _
    have hsum_eq : ∑ q ∈ m.support, m q = k := hm
    rw [hshmeq, hmeq, ← hsum_eq]
    exact hstep m.support (hsum_eq.symm ▸ hk)
  have hsh_Q : polyDegLe (sh Q - Q) (k - 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine polyDegLe_sum _ _ fun m hm => ?_
    have hsm : MvPolynomial.monomial m (Q.coeff m) =
        Q.coeff m • MvPolynomial.monomial m 1 := by simp [MvPolynomial.smul_monomial]
    rw [hsm, map_smul, ← smul_sub]
    refine polyDegLe_smul _ (hsh_mon m ?_)
    have hmem : Q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hw := hQ hmem
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum, mdeg] using hw
  have hsplit : sh P - Q = sh (P - Q) + (sh Q - Q) := by rw [map_sub]; abel
  rw [hsplit]
  exact polyDegLe_add (hsh_deg hsub) hsh_Q

lemma TriData.uhToPoly_hcProj_pbwFilt {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {d : ℕ} {u : EnvAlg g} (hu : u ∈ pbwFilt T.triBasis d) :
    polyDegLe (T.uhToPoly (T.hcProj u)) d := by
  refine Submodule.span_induction ?_ (by simpa using polyDegLe_zero d)
    (fun a b _ _ ha hb => by simp only [map_add]; exact polyDegLe_add ha hb)
    (fun c a _ ha => by simp only [map_smul]; exact polyDegLe_smul c ha) hu
  rintro _ ⟨M, hM, rfl⟩
  rw [T.hcProj_pbwMon]
  split_ifs with h0
  · rw [T.uhToPoly_pbwMon]
    refine polyDegLe_monomial _ _ (le_trans ?_ hM)
    have hle : ∑ q : Fin T.r, M (T.idxH q) ≤ ∑ idx : Fin (T.m + T.r + T.m), M idx := by
      have hinj : Function.Injective T.idxH := fun a b hab =>
        Fin.ext (by simpa [idxH] using congrArg Fin.val hab)
      rw [← Finset.sum_image (f := M) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _
    simpa [mdeg, Finsupp.sum_fintype, partH] using hle
  · simpa using polyDegLe_zero d

lemma TriData.uhToPoly_hcProj_prod_nonH {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k → Fin (T.m + T.r + T.m))
    (hnonH : ∃ s : Fin k, f s ∉ Set.range T.idxH) :
    polyDegLe (T.uhToPoly (T.hcProj
      (((List.finRange k).map (fun s =>
        UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod))) (k - 1) := by
  let xs : List (Fin (T.m + T.r + T.m)) := (List.finRange k).map f
  have hxs_ne : xs ≠ [] := by
    intro h0
    have : xs.length = 0 := by rw [h0]; rfl
    simp [xs] at this; omega
  have hxs_len : xs.length = k := by simp [xs]
  have hsub := prod_iota_basis_sub_mem T.triBasis xs hxs_ne
  rw [hxs_len] at hsub
  have hprod_eq : ((List.finRange k).map (fun s =>
      UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod =
      (xs.map (fun idx => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis idx))).prod := by
    simp [xs, List.map_map, Function.comp_def]
  have hproj0 : T.hcProj (pbwMon T.triBasis (listCounts xs)) = 0 := by
    rw [T.hcProj_pbwMon, if_neg]
    rcases hnonH with ⟨s, hs⟩
    have hmem : f s ∈ xs := List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
    have hcnt_pos : ∀ (l : List (Fin (T.m + T.r + T.m))) (a : Fin (T.m + T.r + T.m)),
        a ∈ l → listCounts l a ≠ 0 := by
      intro l a ha; induction l with
      | nil => cases ha
      | cons b l ih =>
        simp only [listCounts, Finsupp.coe_add, Pi.add_apply]
        rcases List.mem_cons.mp ha with rfl | hal
        · simp
        · have := ih hal; omega
    have hne0 := hcnt_pos xs (f s) hmem
    intro h0
    by_cases h1 : (f s).1 < T.m
    · have : f s = T.idxF ⟨(f s).1, h1⟩ := by ext; rfl
      have hF0 : listCounts xs (f s) = 0 := by
        rw [this]; simpa [partF] using DFunLike.congr_fun h0.1 ⟨(f s).1, h1⟩
      exact hne0 hF0
    · by_cases h2 : (f s).1 < T.m + T.r
      · exact hs ⟨⟨(f s).1 - T.m, by omega⟩, by ext; simp [idxH]; omega⟩
      · have : f s = T.idxE ⟨(f s).1 - (T.m + T.r), by omega⟩ := by ext; simp [idxE]; omega
        have hE0 : listCounts xs (f s) = 0 := by
          rw [this]; simpa [partE] using DFunLike.congr_fun h0.2 ⟨(f s).1 - (T.m + T.r), by omega⟩
        exact hne0 hE0
  have hd := T.uhToPoly_hcProj_pbwFilt hsub
  rwa [map_sub, hproj0, sub_zero, ← hprod_eq] at hd

lemma TriData.uhToPoly_hcProj_prod_H {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {k : ℕ} (f : Fin k → h) :
    T.uhToPoly (T.hcProj
      (((List.finRange k).map (fun s =>
        UniversalEnvelopingAlgebra.ι ℂ (f s : g))).prod)) =
    ∏ s : Fin k, ∑ q : Fin T.r,
      MvPolynomial.C (T.bH.repr (f s) q) * MvPolynomial.X q := by
  let pH : UniversalEnvelopingAlgebra ℂ h :=
    ((List.finRange k).map (fun s => UniversalEnvelopingAlgebra.ι ℂ (f s))).prod
  have hcart : cartanToEnv g h pH =
      ((List.finRange k).map (fun s => UniversalEnvelopingAlgebra.ι ℂ (f s : g))).prod := by
    simp only [pH, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left; intro s _
    change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  rw [← hcart, T.hcProj_cartanToEnv]
  simp only [pH, map_list_prod, List.map_map, Fin.prod_univ_def]
  congr 1; apply List.map_congr_left; intro s _
  simp only [Function.comp]
  conv_lhs => rw [← T.bH.sum_repr (f s)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : T.uhToPoly (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) = MvPolynomial.X q := by
    change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact T.bH.constr_basis ℂ _ q
  rw [h1, Algebra.smul_def, MvPolynomial.algebraMap_eq]

end HarishChandra

/-! ## Section 4: Verma modules, W-invariance, and finite-dimensional simple modules L(μ) -/

section VermaAndSimple

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
variable {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra]

/-- The Borel subalgebra `b⁺ = h ⊕ n⁺` of `g`. -/
noncomputable def borelSubalg (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) : LieSubalgebra ℂ g :=
  { h.toLieSubmodule.toSubmodule ⊔ posRootSubspace g h Ψ with
    lie_mem' := fun {x y} hx hy => by
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hhn : ∀ (a : h) {z : g}, z ∈ posRootSubspace g h Ψ →
          ⁅(a : g), z⁆ ∈ posRootSubspace g h Ψ := by
        intro a z hz
        let S : Submodule ℂ g :=
          { carrier := {w | ⁅(a : g), w⁆ ∈ posRootSubspace g h Ψ}
            add_mem' := fun {u v} hu hv => by
              change ⁅(a : g), u + v⁆ ∈ posRootSubspace g h Ψ
              rw [lie_add]; exact Submodule.add_mem _ hu hv
            zero_mem' := by
              change ⁅(a : g), (0 : g)⁆ ∈ posRootSubspace g h Ψ
              rw [lie_zero]; exact Submodule.zero_mem _
            smul_mem' := fun c u hu => by
              change ⁅(a : g), c • u⁆ ∈ posRootSubspace g h Ψ
              rw [lie_smul]; exact Submodule.smul_mem _ c hu }
        exact (iSup₂_le (fun α hα w hw => by
          show ⁅a, w⁆ ∈ posRootSubspace g h Ψ
          rw [IsKilling.lie_eq_smul_of_mem_rootSpace hw a]
          exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα (Submodule.smul_mem _ _ hw))) :
          posRootSubspace g h Ψ ≤ S) hz
      have h11 : ⁅x₁, y₁⁆ ∈ h.toLieSubmodule.toSubmodule := h.lie_mem hx₁ hy₁
      have h12 : ⁅x₁, y₂⁆ ∈ posRootSubspace g h Ψ := hhn ⟨x₁, hx₁⟩ hy₂
      have h21 : ⁅x₂, y₁⁆ ∈ posRootSubspace g h Ψ := by
        rw [← lie_skew]; exact Submodule.neg_mem _ (hhn ⟨y₁, hy₁⟩ hx₂)
      have h22 : ⁅x₂, y₂⁆ ∈ posRootSubspace g h Ψ := (posNilSubalg B hΨ).lie_mem hx₂ hy₂
      have hsp : ⁅x₁ + x₂, y₁ + y₂⁆ = (⁅x₁, y₁⁆ + ⁅x₁, y₂⁆) + (⁅x₂, y₁⁆ + ⁅x₂, y₂⁆) := by
        simp only [add_lie, lie_add]; abel
      rw [hsp]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left h11) (Submodule.mem_sup_right h12))
        (Submodule.add_mem _ (Submodule.mem_sup_right h21) (Submodule.mem_sup_right h22)) }

/-- Basis `(H_0..H_{r-1}, E_0..E_{m-1})` of `borelSubalg B hΨ`. -/
noncomputable def TriData.borelBasis {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) :
    Module.Basis (Fin (T.r + T.m)) ℂ (borelSubalg B hΨ) := by
  let bSub := borelSubalg B hΨ
  let vec : Fin (T.r + T.m) → bSub := fun i =>
    if hi : i.1 < T.r then
      ⟨(T.bH ⟨i.1, hi⟩ : g), Submodule.mem_sup_left (T.bH ⟨i.1, hi⟩).2⟩
    else
      ⟨T.E ⟨i.1 - T.r, by omega⟩, Submodule.mem_sup_right (by
        rw [T.posRootSubspace_eq_span hΨ]; exact Submodule.subset_span ⟨_, rfl⟩)⟩
  have hli : LinearIndependent ℂ vec := by
    let emb : Fin (T.r + T.m) → Fin (T.m + T.r + T.m) := fun i => ⟨T.m + i.1, by omega⟩
    have hemb : Function.Injective emb := fun a b h1 =>
      Fin.ext (by simpa [emb] using congrArg Fin.val h1)
    have hvec_g : ∀ i : Fin (T.r + T.m), (vec i : g) = T.triBasis (emb i) := by
      intro i
      rw [T.triBasis_apply]
      by_cases hi : i.1 < T.r
      · have he : emb i = T.idxH ⟨i.1, hi⟩ := by ext; simp [emb, idxH]
        rw [he, T.triVec_idxH]; simp [vec, hi]
      · have he : emb i = T.idxE ⟨i.1 - T.r, by omega⟩ := by ext; simp [emb, idxE]; omega
        rw [he, T.triVec_idxE]; simp [vec, hi]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcg : ∑ i : Fin (T.r + T.m), c i • T.triBasis (emb i) = 0 := by
      have := congrArg (fun z : bSub => (z : g)) hc
      simpa [AddSubmonoidClass.coe_finsetSum, hvec_g] using this
    exact Fintype.linearIndependent_iff.mp (T.triBasis.linearIndependent.comp emb hemb) c hcg
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range vec) := by
    rintro ⟨z, hz⟩ _
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₂' : z₂ ∈ Submodule.span ℂ (Set.range T.E) := by
      rwa [T.posRootSubspace_eq_span hΨ] at hz₂
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz₂' with ⟨cE, rfl⟩
    have hz₁_eq : z₁ = ∑ q : Fin T.r, T.bH.repr ⟨z₁, hz₁⟩ q • (T.bH q : g) := by
      have h1 := congrArg (fun a : h => (a : g)) (T.bH.sum_repr ⟨z₁, hz₁⟩).symm
      rw [AddSubmonoidClass.coe_finsetSum] at h1; exact h1
    have heq : (⟨z₁ + ∑ p : Fin T.m, cE p • T.E p, hz⟩ : bSub) =
        (∑ q : Fin T.r, T.bH.repr ⟨z₁, hz₁⟩ q • vec ⟨q.1, by omega⟩) +
        (∑ p : Fin T.m, cE p • vec ⟨T.r + p.1, by omega⟩) := by
      apply Subtype.ext
      simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      congr 1
      · conv_lhs => rw [hz₁_eq]
        exact Finset.sum_congr rfl fun q _ => by simp [vec, q.2]
      · refine Finset.sum_congr rfl fun p _ => ?_
        have hn : ¬ (T.r + p.1 < T.r) := by omega
        have hs : T.r + p.1 - T.r = p.1 := by omega
        simp [vec, hn, hs]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  exact Module.Basis.mk hli hsp

/-- Defining left ideal `I(μ)` of the Verma module `M(μ) = U(g) / I(μ)`. -/
noncomputable def vermaIdeal {Ψ : Set h.root} (mu : Module.Dual ℂ h) :
    Submodule (EnvAlg g) (EnvAlg g) :=
  Submodule.span (EnvAlg g)
    ({u | ∃ x : h,
        u = UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (EnvAlg g) (mu x)} ∪
     {u | ∃ y ∈ posRootSubspace g h Ψ, u = UniversalEnvelopingAlgebra.ι ℂ y})

/-- The Verma module `M(μ) = U(g) ⧸ I(μ)` of highest weight `μ ∈ h*`. -/
abbrev Verma {Ψ : Set h.root} (mu : Module.Dual ℂ h) : Type u :=
  EnvAlg g ⧸ vermaIdeal (g := g) (h := h) (Ψ := Ψ) mu

/-- Canonical highest-weight generator `v_μ` of `Verma μ`. -/
noncomputable def vermaGen {Ψ : Set h.root} (mu : Module.Dual ℂ h) :
    Verma (g := g) (h := h) (Ψ := Ψ) mu :=
  Submodule.Quotient.mk 1

omit [LieAlgebra.IsSimple ℂ g] in
lemma verma_cartan_act {Ψ : Set h.root} (mu : Module.Dual ℂ h) (x : h) :
    UniversalEnvelopingAlgebra.ι ℂ (x : g) •
      vermaGen (g := g) (h := h) (Ψ := Ψ) mu =
    mu x • vermaGen (g := g) (h := h) (Ψ := Ψ) mu := by
  have hmem : UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (EnvAlg g) (mu x) ∈
      vermaIdeal (g := g) (h := h) (Ψ := Ψ) mu :=
    Submodule.subset_span (Or.inl ⟨x, rfl⟩)
  have hq : (Submodule.Quotient.mk
      (UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (EnvAlg g) (mu x)) :
      Verma (g := g) (h := h) (Ψ := Ψ) mu) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  change Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι ℂ (x : g) * 1) =
    Submodule.Quotient.mk (mu x • (1 : EnvAlg g))
  rw [mul_one, ← Algebra.algebraMap_eq_smul_one, ← sub_eq_zero]
  exact hq

omit [LieAlgebra.IsSimple ℂ g] in
lemma verma_pos_act {Ψ : Set h.root} (mu : Module.Dual ℂ h)
    {y : g} (hy : y ∈ posRootSubspace g h Ψ) :
    UniversalEnvelopingAlgebra.ι ℂ y • vermaGen (g := g) (h := h) (Ψ := Ψ) mu = 0 := by
  change Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι ℂ y * 1) = 0
  rw [mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩)

lemma TriData.verma_monF_linearIndependent {B : (IsKilling.rootSystem h).Base}
    (T : TriData g h B) {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) :
    LinearIndependent ℂ (fun I : Fin T.m →₀ ℕ =>
      (Submodule.Quotient.mk (T.monF I) : Verma (g := g) (h := h) (Ψ := Ψ) mu)) := by
  let proj : EnvAlg g →ₗ[ℂ] ((Fin T.m →₀ ℕ) →₀ ℂ) :=
    (pbwBasis T.triBasis).constr ℂ fun M =>
      if T.partE M = 0 then
        evalWeight g h mu (pbwMon T.bH (T.partH M)) • Finsupp.single (T.partF M) 1
      else 0
  have hproj_pbw : ∀ M : Fin (T.m + T.r + T.m) →₀ ℕ,
      proj (pbwMon T.triBasis M) =
        if T.partE M = 0 then
          evalWeight g h mu (pbwMon T.bH (T.partH M)) • Finsupp.single (T.partF M) 1
        else 0 := fun M => by
    rw [← pbwBasis_apply]; exact (pbwBasis T.triBasis).constr_basis ℂ _ M
  let bSub := borelSubalg B hΨ
  let bB := T.borelBasis hΨ
  have hbB_H : ∀ q : Fin T.r, (bB ⟨q.1, by omega⟩ : g) = (T.bH q : g) := fun q => by
    simp [bB, borelBasis, q.2]
  have hbB_E : ∀ p : Fin T.m, (bB ⟨T.r + p.1, by omega⟩ : g) = T.E p := fun p => by
    have hn : ¬ (T.r + p.1 < T.r) := by omega
    have hs : T.r + p.1 - T.r = p.1 := by omega
    simp [bB, borelBasis, hn, hs]
  let _ : LieRing (EnvAlg g) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (EnvAlg g) := LieAlgebra.ofAssociativeAlgebra
  let bToEnv : UniversalEnvelopingAlgebra ℂ bSub →ₐ[ℂ] EnvAlg g :=
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp bSub.incl)
  let bCharLin : bSub →ₗ[ℂ] ℂ :=
    bB.constr ℂ fun i => if hi : i.1 < T.r then mu (T.bH ⟨i.1, hi⟩) else 0
  have hbChar_H : ∀ x : h,
      bCharLin ⟨(x : g), Submodule.mem_sup_left x.2⟩ = mu x := by
    intro x
    have hxeq : (⟨(x : g), Submodule.mem_sup_left x.2⟩ : bSub) =
        ∑ q : Fin T.r, T.bH.repr x q • bB ⟨q.1, by omega⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun a : h => (a : g)) (T.bH.sum_repr x).symm
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hbB_H] using h1
    rw [hxeq, map_sum]
    conv_rhs => rw [← T.bH.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    simp only [bCharLin, Module.Basis.constr_basis, dif_pos q.2]
  have hbChar_pos : ∀ {y : g} (hy : y ∈ posRootSubspace g h Ψ),
      bCharLin ⟨y, Submodule.mem_sup_right hy⟩ = 0 := by
    intro y hy
    have hy' : y ∈ Submodule.span ℂ (Set.range T.E) := by
      rwa [T.posRootSubspace_eq_span hΨ] at hy
    rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy' with ⟨c, rfl⟩
    have hyeq : (⟨∑ p : Fin T.m, c p • T.E p, Submodule.mem_sup_right hy⟩ : bSub) =
        ∑ p : Fin T.m, c p • bB ⟨T.r + p.1, by omega⟩ := by
      apply Subtype.ext; simp [AddSubmonoidClass.coe_finsetSum, hbB_E]
    rw [hyeq, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hn : ¬ (T.r + p.1 < T.r) := by omega
    simp only [bCharLin, map_smul, Module.Basis.constr_basis, dif_neg hn, smul_zero]
  have hbChar_lie : ∀ a b : bSub, bCharLin ⁅a, b⁆ = 0 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have hhn : ∀ (x : h) {z : g}, z ∈ posRootSubspace g h Ψ →
        ⁅(x : g), z⁆ ∈ posRootSubspace g h Ψ := by
      intro x z hz
      let S : Submodule ℂ g :=
        { carrier := {w | ⁅(x : g), w⁆ ∈ posRootSubspace g h Ψ}
          add_mem' := fun {u v} hu hv => by
            change ⁅(x : g), u + v⁆ ∈ posRootSubspace g h Ψ
            rw [lie_add]; exact Submodule.add_mem _ hu hv
          zero_mem' := by
            change ⁅(x : g), (0 : g)⁆ ∈ posRootSubspace g h Ψ
            rw [lie_zero]; exact Submodule.zero_mem _
          smul_mem' := fun c u hu => by
            change ⁅(x : g), c • u⁆ ∈ posRootSubspace g h Ψ
            rw [lie_smul]; exact Submodule.smul_mem _ c hu }
      exact (iSup₂_le (fun α hα w hw => by
        show ⁅x, w⁆ ∈ posRootSubspace g h Ψ
        rw [IsKilling.lie_eq_smul_of_mem_rootSpace hw x]
        exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα (Submodule.smul_mem _ _ hw))) :
        posRootSubspace g h Ψ ≤ S) hz
    have h11 : ⁅a₁, b₁⁆ = 0 := by
      have := congrArg (fun z : h => (z : g)) (LieModule.IsTrivial.trivial (⟨a₁, ha₁⟩ : h) ⟨b₁, hb₁⟩)
      simpa using this
    have hpos : ⁅a₁ + a₂, b₁ + b₂⁆ ∈ posRootSubspace g h Ψ := by
      simp only [add_lie, lie_add, h11, zero_add]
      have h12 : ⁅a₁, b₂⁆ ∈ posRootSubspace g h Ψ := hhn ⟨a₁, ha₁⟩ hb₂
      have h21 : ⁅a₂, b₁⁆ ∈ posRootSubspace g h Ψ := by
        rw [← lie_skew]; exact (posRootSubspace g h Ψ).neg_mem (hhn ⟨b₁, hb₁⟩ ha₂)
      have ha₂' : a₂ ∈ posNilSubalg B hΨ := ha₂
      have hb₂' : b₂ ∈ posNilSubalg B hΨ := hb₂
      have h22 : ⁅a₂, b₂⁆ ∈ posRootSubspace g h Ψ := (posNilSubalg B hΨ).lie_mem ha₂' hb₂'
      exact (posRootSubspace g h Ψ).add_mem h21 ((posRootSubspace g h Ψ).add_mem h12 h22)
    exact hbChar_pos hpos
  let bEps : UniversalEnvelopingAlgebra ℂ bSub →ₐ[ℂ] ℂ :=
    let _ : LieRing ℂ := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
    UniversalEnvelopingAlgebra.lift ℂ
      { toLinearMap := bCharLin
        map_lie' := fun {a b} =>
          (hbChar_lie a b).trans (sub_eq_zero.mpr (mul_comm _ _)).symm }
  have hbToEnv_mon : ∀ (J : Fin T.r →₀ ℕ) (K : Fin T.m →₀ ℕ),
      let N : Fin (T.r + T.m) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
        if hi : i.1 < T.r then J ⟨i.1, hi⟩ else K ⟨i.1 - T.r, by omega⟩
      bToEnv (pbwMon bB N) = cartanToEnv g h (pbwMon T.bH J) * T.monE K ∧
      bEps (pbwMon bB N) =
        if K = 0 then evalWeight g h mu (pbwMon T.bH J) else 0 := by
    intro J K N
    constructor
    · unfold pbwMon TriData.monE
      rw [list_finRange_add T.r T.m, List.map_append, List.prod_append, map_mul,
        map_list_prod, map_list_prod, map_list_prod]
      simp only [List.map_map]
      congr 1
      · congr 1; apply List.map_congr_left; intro q _
        have h1 : bToEnv (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q))) =
            cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) := by
          change (UniversalEnvelopingAlgebra.lift ℂ _) _ = (UniversalEnvelopingAlgebra.lift ℂ _) _
          rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
          exact congrArg (UniversalEnvelopingAlgebra.ι ℂ) (hbB_H q)
        have hN : N (Fin.castAdd T.m q) = J q := by simp [N, q.2]
        change bToEnv (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q)) ^
            N (Fin.castAdd T.m q)) =
          cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ (T.bH q) ^ J q)
        rw [map_pow, map_pow, h1, hN]
      · congr 1; apply List.map_congr_left; intro p _
        have h1 : bToEnv (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p))) =
            UniversalEnvelopingAlgebra.ι ℂ (T.E p) := by
          change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]
          exact congrArg (UniversalEnvelopingAlgebra.ι ℂ) (hbB_E p)
        have hn : ¬ (T.r + p.1 < T.r) := by omega
        have hs : T.r + p.1 - T.r = p.1 := by omega
        have hN : N (Fin.natAdd T.r p) = K p := by simp [N, hn, hs]
        change bToEnv (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p)) ^
            N (Fin.natAdd T.r p)) = UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ K p
        rw [map_pow, h1, hN]
    · unfold pbwMon
      rw [list_finRange_add T.r T.m, List.map_append, List.prod_append, map_mul,
        map_list_prod, map_list_prod]
      simp only [List.map_map]
      change ((List.finRange T.r).map (fun q =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q)) ^
            N (Fin.castAdd T.m q)))).prod *
        ((List.finRange T.m).map (fun p =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p)) ^
            N (Fin.natAdd T.r p)))).prod = _
      have hHpart : ((List.finRange T.r).map (fun q =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q)) ^
            N (Fin.castAdd T.m q)))).prod =
          ((List.finRange T.r).map (fun q =>
            evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (T.bH q) ^ J q))).prod := by
        congr 1; apply List.map_congr_left; intro q _
        have h1 : bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q))) =
            evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) := by
          change (UniversalEnvelopingAlgebra.lift ℂ _) _ = (UniversalEnvelopingAlgebra.lift ℂ _) _
          rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
          exact bB.constr_basis ℂ _ (Fin.castAdd T.m q) |>.trans (dif_pos q.2)
        rw [map_pow, map_pow, h1]; congr 1; simp [N]
      have hEpart : ((List.finRange T.m).map (fun p =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p)) ^
            N (Fin.natAdd T.r p)))).prod = if K = 0 then 1 else 0 := by
        have h1 : ∀ p : Fin T.m,
            bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p))) = 0 := fun p => by
          change (UniversalEnvelopingAlgebra.lift ℂ _) _ = 0
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]
          have hn : ¬ (T.r + p.1 < T.r) := by omega
          exact (bB.constr_basis ℂ _ (Fin.natAdd T.r p)).trans (dif_neg hn)
        have hN : ∀ p : Fin T.m, N (Fin.natAdd T.r p) = K p := fun p => by
          have hn : ¬ (T.r + p.1 < T.r) := by omega
          have hs : T.r + p.1 - T.r = p.1 := by omega
          simp [N, hn, hs]
        by_cases hK : K = 0
        · subst hK
          have hl : ∀ l : List (Fin T.m), (l.map (fun _ : Fin T.m => (1 : ℂ))).prod = 1 := by
            intro l; induction l with
            | nil => rfl
            | cons _ l ih => rw [List.map_cons, List.prod_cons, one_mul, ih]
          have hlm : ((List.finRange T.m).map (fun p =>
              bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p)) ^
                N (Fin.natAdd T.r p)))) = (List.finRange T.m).map (fun _ => (1 : ℂ)) :=
            List.map_congr_left fun p _ => by simp [hN]
          rw [hlm, hl, if_pos rfl]
        · rw [if_neg hK]
          have hex : ∃ p : Fin T.m, K p ≠ 0 := by by_contra! hall; exact hK (Finsupp.ext hall)
          rcases hex with ⟨p, hp⟩
          apply List.prod_eq_zero
          rw [List.mem_map]
          exact ⟨p, List.mem_finRange p, by rw [map_pow, h1 p, hN p, zero_pow hp]⟩
      change ((List.finRange T.r).map (fun q =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.castAdd T.m q)) ^
            N (Fin.castAdd T.m q)))).prod *
        ((List.finRange T.m).map (fun p =>
          bEps (UniversalEnvelopingAlgebra.ι ℂ (bB (Fin.natAdd T.r p)) ^
            N (Fin.natAdd T.r p)))).prod = _
      rw [hHpart, hEpart]
      split_ifs
      · rw [mul_one, map_list_prod, List.map_map]; rfl
      · rw [mul_zero]
  have hproj_monF_b : ∀ (I : Fin T.m →₀ ℕ) (w : UniversalEnvelopingAlgebra ℂ bSub),
      proj (T.monF I * bToEnv w) = bEps w • Finsupp.single I 1 := by
    intro I w
    conv_lhs => rw [← (pbwBasis bB).linearCombination_repr w]
    conv_rhs => rw [← (pbwBasis bB).linearCombination_repr w]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_smul,
      mul_smul_comm, map_smul, smul_assoc, pbwBasis_apply]
    refine Finset.sum_congr rfl fun N _ => ?_
    congr 1
    let J : Fin T.r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => N ⟨q.1, by omega⟩
    let K : Fin T.m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => N ⟨T.r + p.1, by omega⟩
    have hNeq : (Finsupp.equivFunOnFinite.symm fun i : Fin (T.r + T.m) =>
        if hi : i.1 < T.r then J ⟨i.1, hi⟩ else K ⟨i.1 - T.r, by omega⟩) = N := by
      ext i
      change (if hi : i.1 < T.r then J ⟨i.1, hi⟩ else K ⟨i.1 - T.r, by omega⟩) = N i
      simp only [J, K, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with hi
      · rfl
      · congr 1; ext; simp; omega
    rcases hbToEnv_mon J K with ⟨h1, h2⟩
    rw [hNeq] at h1 h2
    rw [h1, h2, ← mul_assoc]
    let M := T.joinIdx I J K
    have hfac : T.monF I * cartanToEnv g h (pbwMon T.bH J) * T.monE K = pbwMon T.triBasis M := by
      rw [T.pbwMon_factor M, T.partF_join, T.partH_join, T.partE_join]
    rw [hfac, hproj_pbw, T.partF_join, T.partH_join, T.partE_join]
    split_ifs <;> simp
  have hproj_mul_ker : ∀ (u : EnvAlg g) (w : UniversalEnvelopingAlgebra ℂ bSub),
      bEps w = 0 → proj (u * bToEnv w) = 0 := by
    intro u w hw
    rw [← (pbwBasis T.triBasis).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun M _ => ?_
    rw [smul_mul_assoc, map_smul, pbwBasis_apply, T.pbwMon_factor]
    let N : Fin (T.r + T.m) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
      if hi : i.1 < T.r then T.partH M ⟨i.1, hi⟩ else T.partE M ⟨i.1 - T.r, by omega⟩
    have h1 := (hbToEnv_mon (T.partH M) (T.partE M)).1
    have hmul : T.monF (T.partF M) * cartanToEnv g h (pbwMon T.bH (T.partH M)) *
        T.monE (T.partE M) * bToEnv w =
        T.monF (T.partF M) * bToEnv (pbwMon bB N * w) := by
      rw [map_mul, h1]; noncomm_ring
    rw [hmul, hproj_monF_b, map_mul, hw, mul_zero, zero_smul, smul_zero]
  let K : Submodule (EnvAlg g) (EnvAlg g) :=
    { carrier := {u | ∀ a : EnvAlg g, proj (a * u) = 0}
      add_mem' := fun {u v} hu hv a => by rw [mul_add, map_add, hu a, hv a, add_zero]
      zero_mem' := fun a => by rw [mul_zero, map_zero]
      smul_mem' := fun r u hu a => by change proj (a * (r * u)) = 0; rw [← mul_assoc]; exact hu _ }
  have hKle : vermaIdeal (g := g) (h := h) (Ψ := Ψ) mu ≤ K := by
    unfold vermaIdeal; rw [Submodule.span_le]
    rintro _ (⟨x, rfl⟩ | ⟨y, hy, rfl⟩) a
    · let xb : bSub := ⟨(x : g), Submodule.mem_sup_left x.2⟩
      let w : UniversalEnvelopingAlgebra ℂ bSub :=
        UniversalEnvelopingAlgebra.ι ℂ xb -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ bSub) (mu x)
      have hbw : bToEnv w =
          UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (EnvAlg g) (mu x) := by
        simp only [w, map_sub, AlgHom.commutes]
        congr 1
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      have hkw : bEps w = 0 := by
        simp only [w, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        have h1 : bEps (UniversalEnvelopingAlgebra.ι ℂ xb) = mu x := by
          change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact hbChar_H x
        rw [h1, sub_self]
      rw [← hbw]; exact hproj_mul_ker a w hkw
    · let yb : bSub := ⟨y, Submodule.mem_sup_right hy⟩
      let w := UniversalEnvelopingAlgebra.ι ℂ yb
      have hbw : bToEnv w = UniversalEnvelopingAlgebra.ι ℂ y := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      have hkw : bEps w = 0 := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = 0
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact hbChar_pos hy
      rw [← hbw]; exact hproj_mul_ker a w hkw
  have hproj_monF : ∀ I : Fin T.m →₀ ℕ, proj (T.monF I) = Finsupp.single I 1 := fun I => by
    simpa using hproj_monF_b I 1
  rw [linearIndependent_iff']
  intro s c hsum I hI
  have hmem : ∑ I' ∈ s, c I' • T.monF I' ∈ vermaIdeal (g := g) (h := h) (Ψ := Ψ) mu := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hmk : (Submodule.Quotient.mk (∑ I' ∈ s, c I' • T.monF I') :
        Verma (g := g) (h := h) (Ψ := Ψ) mu) =
        ∑ I' ∈ s, c I' • Submodule.Quotient.mk (T.monF I') := by
      let qL : EnvAlg g →ₗ[ℂ] Verma (g := g) (h := h) (Ψ := Ψ) mu :=
        { toFun := Submodule.Quotient.mk
          map_add' := fun _ _ => rfl
          map_smul' := fun r a => by
            change Submodule.Quotient.mk (r • a) = r • Submodule.Quotient.mk a
            rfl }
      exact map_sum qL (fun I' => c I' • T.monF I') s |>.trans
        (Finset.sum_congr rfl fun I' _ => qL.map_smul (c I') (T.monF I'))
    rw [hmk]; exact hsum
  have h0 : proj (∑ I' ∈ s, c I' • T.monF I') = 0 := by
    simpa using hKle hmem 1
  have hI0 := DFunLike.congr_fun h0 I
  simp only [map_sum, map_smul, hproj_monF, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finsupp.coe_zero, Pi.zero_apply] at hI0
  simpa [hI] using hI0

lemma TriData.verma_monF_span {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) (mu : Module.Dual ℂ h) :
    Submodule.span ℂ (Set.range (fun I : Fin T.m →₀ ℕ =>
      (Submodule.Quotient.mk (T.monF I) : Verma (g := g) (h := h) (Ψ := Ψ) mu))) = ⊤ := by
  let qL : EnvAlg g →ₗ[ℂ] Verma (g := g) (h := h) (Ψ := Ψ) mu :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcart_eq : ∀ p : UniversalEnvelopingAlgebra ℂ h,
      qL (cartanToEnv g h p) = evalWeight g h mu p • qL 1 := by
    have hpow : ∀ (q : Fin T.r) (e : ℕ) (v : EnvAlg g),
        qL (v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e) =
          (mu (T.bH q) ^ e) • qL v := by
      intro q e; induction e with
      | zero => intro v; simp
      | succ e ih =>
        intro v
        have hstep : qL (v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e *
            UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g)) =
            mu (T.bH q) • qL (v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e) := by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]
          have heq : v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e *
                UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) -
              mu (T.bH q) • (v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e) =
              (v * UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ e) •
                (UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) -
                  algebraMap ℂ (EnvAlg g) (mu (T.bH q))) := by
            simp [smul_eq_mul, mul_sub, Algebra.commutes, Algebra.smul_def]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨T.bH q, rfl⟩))
        rw [pow_succ, ← mul_assoc, hstep, ih, smul_smul, pow_succ, mul_comm (mu (T.bH q))]
    have hlist : ∀ (J : Fin T.r →₀ ℕ) (l : List (Fin T.r)) (v : EnvAlg g),
        qL (v * (l.map (fun q => UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ J q)).prod) =
          (l.map (fun q => mu (T.bH q) ^ J q)).prod • qL v := by
      intro J l; induction l with
      | nil => intro v; simp
      | cons q l ih =>
        intro v
        simp only [List.map_cons, List.prod_cons, ← mul_assoc, ih, hpow, smul_smul, mul_comm]
    intro p
    rw [← (pbwBasis T.bH).linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_smul, smul_assoc, pbwBasis_apply]
    congr 1
    have h1 : cartanToEnv g h (pbwMon T.bH J) =
        1 * ((List.finRange T.r).map (fun q =>
          UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) ^ J q)).prod := by
      rw [one_mul, pbwMon, map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left; intro q _
      have hc : cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) =
          UniversalEnvelopingAlgebra.ι ℂ (T.bH q : g) := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      simp only [Function.comp_apply, map_pow, hc]
    have h2 : evalWeight g h mu (pbwMon T.bH J) =
        ((List.finRange T.r).map (fun q => mu (T.bH q) ^ J q)).prod := by
      rw [pbwMon, map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left; intro q _
      have hc : evalWeight g h mu (UniversalEnvelopingAlgebra.ι ℂ (T.bH q)) = mu (T.bH q) := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      simp only [Function.comp_apply, map_pow, hc]
    rw [h1, h2, hlist]
  rw [eq_top_iff]
  rintro z _
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change qL u ∈ _
  rw [← (pbwBasis T.triBasis).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun M _ => ?_
  rw [map_smul, pbwBasis_apply, T.pbwMon_factor]
  refine Submodule.smul_mem _ _ ?_
  by_cases hE0 : T.partE M = 0
  · rw [hE0, T.monE_zero, mul_one]
    have hmul : qL (T.monF (T.partF M) * cartanToEnv g h (pbwMon T.bH (T.partH M))) =
        evalWeight g h mu (pbwMon T.bH (T.partH M)) • qL (T.monF (T.partF M)) := by
      have h1 : qL (cartanToEnv g h (pbwMon T.bH (T.partH M))) =
          qL (evalWeight g h mu (pbwMon T.bH (T.partH M)) • 1) := by
        rw [hcart_eq, map_smul]
      change T.monF (T.partF M) • qL (cartanToEnv g h (pbwMon T.bH (T.partH M))) = _
      rw [h1]
      change Submodule.Quotient.mk (T.monF (T.partF M) *
          (evalWeight g h mu (pbwMon T.bH (T.partH M)) • 1)) = _
      rw [mul_smul_comm, mul_one]; rfl
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T.partF M, rfl⟩)
  · have hex : ∃ p : Fin T.m, T.partE M p ≠ 0 := by
      by_contra! hall; exact hE0 (Finsupp.ext hall)
    let S := (T.partE M).support
    have hSne : S.Nonempty := by
      rcases hex with ⟨p, hp⟩; exact ⟨p, Finsupp.mem_support_iff.mpr hp⟩
    let p₀ := S.max' hSne
    have hp₀ : T.partE M p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem S hSne)
    have hmax : ∀ p : Fin T.m, p₀ < p → T.partE M p = 0 := fun p hp =>
      by_contra fun h1 => not_lt_of_ge (Finset.le_max' S p (Finsupp.mem_support_iff.mpr h1)) hp
    have haux : ∀ l : List (Fin T.m), l.Pairwise (· < ·) → p₀ ∈ l →
        (∀ p ∈ l, p₀ < p → T.partE M p = 0) →
        ∃ v, (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod =
          v * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := by
      intro l hpw hmem hz
      induction l with
      | nil => cases hmem
      | cons a l ih =>
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have htail : (l.map (fun p =>
              UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod = 1 := by
            have h1 : l.map (fun p =>
                UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p) =
                l.map (fun _ => (1 : EnvAlg g)) :=
              List.map_congr_left fun p hp => by
                simp [hz p (List.mem_cons_of_mem p₀ hp) (hpw.1 p hp)]
            rw [h1]
            simp
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
          exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) ^ k, by rw [List.map_cons, List.prod_cons, htail, mul_one, hk, pow_succ]⟩
        · rcases ih hpw.2 hmem' (fun p hp hlt => hz p (List.mem_cons_of_mem a hp) hlt) with ⟨v, hv⟩
          exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E a) ^ T.partE M a * v, by rw [List.map_cons, List.prod_cons, hv, mul_assoc]⟩
    rcases haux (List.finRange T.m) (List.pairwise_lt_finRange T.m) (List.mem_finRange p₀)
      (fun p _ hlt => hmax p hlt) with ⟨v, hv⟩
    have hq0 : qL (T.monF (T.partF M) * cartanToEnv g h (pbwMon T.bH (T.partH M)) *
        T.monE (T.partE M)) = 0 := by
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hme : T.monE (T.partE M) = v * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := hv
      rw [hme, ← mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨T.E p₀, ?_, rfl⟩))
      rw [T.posRootSubspace_eq_span hΨ]; exact Submodule.subset_span ⟨p₀, rfl⟩
    rw [hq0]; exact Submodule.zero_mem _

/-- Action of a central element `D ∈ Z(U(g))` on any highest-weight vector of weight `ν`. -/
lemma TriData.center_act_hw {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {M : Type u} [AddCommGroup M] [Module ℂ M] [Module (EnvAlg g) M]
    [IsScalarTower ℂ (EnvAlg g) M]
    (D : EnvCenter g) (nu : Module.Dual ℂ h) (v : M)
    (hcart : ∀ x : h, UniversalEnvelopingAlgebra.ι ℂ (x : g) • v = nu x • v)
    (hpos : ∀ y ∈ posRootSubspace g h Ψ, UniversalEnvelopingAlgebra.ι ℂ y • v = 0) :
    D.1 • v = evalWeight g h nu (T.hcProj D.1) • v := by
  have hkill : (D.1 - cartanToEnv g h (T.hcProj D.1)) • v = 0 := by
    refine Submodule.span_induction ?_ (zero_smul _ v)
      (fun a b _ _ ha hb => by rw [add_smul, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_assoc c a v, ha, smul_zero])
      (T.center_sub_hcProj_in_right_pos hΨ D)
    rintro _ ⟨w, y, hy, rfl⟩
    rw [mul_smul, hpos y hy, smul_zero]
  have hcart_act : ∀ p : UniversalEnvelopingAlgebra ℂ h,
      cartanToEnv g h p • v = evalWeight g h nu p • v := by
    let A : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ h) :=
      { carrier := {p | cartanToEnv g h p • v = evalWeight g h nu p • v}
        mul_mem' := fun {p₁ p₂} h₁ h₂ => by
          show cartanToEnv g h (p₁ * p₂) • v = evalWeight g h nu (p₁ * p₂) • v
          rw [map_mul, mul_smul, h₂, ← algebraMap_smul (EnvAlg g), ← mul_smul,
            ← Algebra.commutes, mul_smul, algebraMap_smul, h₁, smul_smul, map_mul, mul_comm]
        one_mem' := by show cartanToEnv g h 1 • v = evalWeight g h nu 1 • v; simp
        add_mem' := fun {p₁ p₂} h₁ h₂ => by
          show cartanToEnv g h (p₁ + p₂) • v = evalWeight g h nu (p₁ + p₂) • v
          rw [map_add, add_smul, h₁, h₂, map_add, add_smul]
        algebraMap_mem' := fun c => by
          simp [Algebra.algebraMap_eq_smul_one] }
    have htop : A = ⊤ := by
      rw [eq_top_iff, ← pbw_ad_gen (L := h), Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      change cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ x) • v =
        evalWeight g h nu (UniversalEnvelopingAlgebra.ι ℂ x) • v
      have h1 : cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ x) =
          UniversalEnvelopingAlgebra.ι ℂ (x : g) := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      have h2 : evalWeight g h nu (UniversalEnvelopingAlgebra.ι ℂ x) = nu x := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [h1, h2, hcart x]
    intro p
    have hp : p ∈ A := htop.symm ▸ Algebra.mem_top
    exact hp
  have h1 : D.1 • v = cartanToEnv g h (T.hcProj D.1) • v := by
    rwa [sub_smul, sub_eq_zero] at hkill
  rw [h1, hcart_act]

/-- Construct a `LieModule ℂ g M` from a compatible `EnvAlg g`-module `M`. -/
lemma sl2_verma_singular (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {M : Type u} [AddCommGroup M] [Module ℂ M] [Module (EnvAlg g) M]
    [IsScalarTower ℂ (EnvAlg g) M]
    (mu : Module.Dual ℂ h) (v : M)
    (hcart : ∀ x : h, UniversalEnvelopingAlgebra.ι ℂ (x : g) • v = mu x • v)
    (hpos : ∀ y ∈ posRootSubspace g h Ψ, UniversalEnvelopingAlgebra.ι ℂ y • v = 0)
    (j : B.support) (k : ℕ) (hmu_j : mu (IsKilling.coroot j.1.1) = (k : ℂ))
    {hj ej fj : g} (ht : IsSl2Triple hj ej fj)
    (hej : ej ∈ genWeightSpace g (j.1.1 : h → ℂ))
    (hfj : fj ∈ genWeightSpace g (-(j.1.1 : h → ℂ))) :
    let w := (UniversalEnvelopingAlgebra.ι ℂ fj ^ (k + 1)) • v
    (∀ x : h, UniversalEnvelopingAlgebra.ι ℂ (x : g) • w =
      (mu - ((k + 1 : ℕ) : ℂ) • (j.1.1 : Module.Dual ℂ h)) x • w) ∧
    (∀ y ∈ posRootSubspace g h Ψ, UniversalEnvelopingAlgebra.ι ℂ y • w = 0) := by
  have hhj : hj = (IsKilling.coroot j.1.1 : g) :=
    ht.h_eq_coroot (LieSubalgebra.isNonZero_coe_root j.1) hej hfj
  have hpow_wt : ∀ (n : ℕ) (x : h),
      UniversalEnvelopingAlgebra.ι ℂ (x : g) •
        ((UniversalEnvelopingAlgebra.ι ℂ fj ^ n) • v) =
      (mu x - (n : ℂ) * j.1.1 x) • ((UniversalEnvelopingAlgebra.ι ℂ fj ^ n) • v) := by
    intro n x; induction n with
    | zero => simpa using hcart x
    | succ n ih =>
      have hcomm : UniversalEnvelopingAlgebra.ι ℂ fj •
          ((mu x - (n : ℂ) * j.1.1 x) • (UniversalEnvelopingAlgebra.ι ℂ fj ^ n • v)) =
          (mu x - (n : ℂ) * j.1.1 x) •
            (UniversalEnvelopingAlgebra.ι ℂ fj • (UniversalEnvelopingAlgebra.ι ℂ fj ^ n • v)) := by
        rw [← algebraMap_smul (EnvAlg g) (mu x - (n : ℂ) * j.1.1 x), ← mul_smul,
          ← Algebra.commutes, mul_smul, algebraMap_smul]
      simp only [pow_succ', mul_smul]
      have h1 : UniversalEnvelopingAlgebra.ι ℂ (x : g) •
          (UniversalEnvelopingAlgebra.ι ℂ fj • (UniversalEnvelopingAlgebra.ι ℂ fj ^ n • v)) =
          UniversalEnvelopingAlgebra.ι ℂ fj •
            ((mu x - (n : ℂ) * j.1.1 x) • (UniversalEnvelopingAlgebra.ι ℂ fj ^ n • v)) +
          (-j.1.1 x) •
            (UniversalEnvelopingAlgebra.ι ℂ fj • (UniversalEnvelopingAlgebra.ι ℂ fj ^ n • v)) := by
        have hxf : ⁅(x : g), fj⁆ = (-j.1.1 x) • fj := by
          have h0 : ⁅x, fj⁆ = (-(j.1.1 : h → ℂ)) x • fj :=
            IsKilling.lie_eq_smul_of_mem_rootSpace hfj x
          exact h0
        rw [← ih, ← mul_smul, iota_lie_eq, hxf, map_smul, add_smul, mul_smul]
        congr 1
        rw [← algebraMap_smul (EnvAlg g) (-j.1.1 x), smul_assoc, algebraMap_smul]
      rw [h1, hcomm, ← add_smul]
      congr 1; push_cast; ring
  have hej_pow : ∀ n : ℕ,
      UniversalEnvelopingAlgebra.ι ℂ ej •
        ((UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1)) • v) =
      (((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) •
        ((UniversalEnvelopingAlgebra.ι ℂ fj ^ n) • v) := by
    intro n; induction n with
    | zero =>
      have hej0 : UniversalEnvelopingAlgebra.ι ℂ ej • v = 0 :=
        hpos ej (Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem (by rw [hΨ]; exact B.isPos_of_mem_support j.2) hej))
      simp only [zero_add, pow_one, pow_zero, one_smul, Nat.cast_zero, sub_zero, one_mul]
      rw [← mul_smul, iota_lie_eq, ht.lie_e_f, hhj, add_smul, mul_smul, hej0, smul_zero,
        zero_add, hcart, hmu_j]
    | succ n ih =>
      have hstep : UniversalEnvelopingAlgebra.ι ℂ ej •
          (UniversalEnvelopingAlgebra.ι ℂ fj •
            (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1) • v)) =
          UniversalEnvelopingAlgebra.ι ℂ fj •
            (UniversalEnvelopingAlgebra.ι ℂ ej •
              (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1) • v)) +
          UniversalEnvelopingAlgebra.ι ℂ (IsKilling.coroot j.1.1 : g) •
            (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1) • v) := by
        rw [← mul_smul, iota_lie_eq, ht.lie_e_f, hhj, add_smul, mul_smul]
      have hcomm : ∀ c : ℂ, ∀ z : M,
          UniversalEnvelopingAlgebra.ι ℂ fj • (c • z) =
            c • (UniversalEnvelopingAlgebra.ι ℂ fj • z) := fun c z => by
        rw [← algebraMap_smul (EnvAlg g) c, ← mul_smul, ← Algebra.commutes,
          mul_smul, algebraMap_smul]
      have hstep2 : UniversalEnvelopingAlgebra.ι ℂ ej •
          (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1 + 1) • v) =
          UniversalEnvelopingAlgebra.ι ℂ fj •
            (UniversalEnvelopingAlgebra.ι ℂ ej •
              (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1) • v)) +
          UniversalEnvelopingAlgebra.ι ℂ (IsKilling.coroot j.1.1 : g) •
            (UniversalEnvelopingAlgebra.ι ℂ fj ^ (n + 1) • v) := by
        rw [pow_succ' _ (n + 1), mul_smul, hstep]
      rw [hstep2, ih, hcomm, hpow_wt (n + 1), hmu_j,
        IsKilling.root_apply_coroot (LieSubalgebra.isNonZero_coe_root j.1),
        ← mul_smul, ← pow_succ', ← add_smul]
      congr 1; push_cast; ring
  refine ⟨fun x => ?_, ?_⟩
  · simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hpow_wt (k + 1) x
  · refine kill_posRootSubspace_of_simple B hΨ _ fun i y hy => ?_
    by_cases hij : i = j
    · subst hij
      have hfr : Module.finrank ℂ (genWeightSpace g (i.1.1 : h → ℂ)) = 1 :=
        IsKilling.finrank_rootSpace_eq_one _ (LieSubalgebra.isNonZero_coe_root i.1)
      have hsp : Submodule.span ℂ ({ej} : Set g) =
          (genWeightSpace g (i.1.1 : h → ℂ)).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hej)
          (by rw [finrank_span_singleton ht.e_ne_zero]; exact hfr.symm)
      have hy' : y ∈ Submodule.span ℂ ({ej} : Set g) := by rw [hsp]; exact hy
      rcases Submodule.mem_span_singleton.mp hy' with ⟨c, hc⟩
      rw [← hc]
      rw [map_smul, Algebra.smul_def, mul_smul]
      have hk0 := hej_pow k
      simp only [sub_self, mul_zero, zero_smul] at hk0
      change algebraMap ℂ (EnvAlg g) c • (UniversalEnvelopingAlgebra.ι ℂ ej • _) = 0
      rw [hk0, smul_zero]
    · have hlie0 : ⁅y, fj⁆ = 0 := by
        have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hy hfj
        have hbot : genWeightSpace g ((i.1.1 : h → ℂ) + -(j.1.1 : h → ℂ)) = ⊥ := by
          by_contra hne
          let wt : Weight ℂ h g := ⟨(i.1.1 : h → ℂ) + -(j.1.1 : h → ℂ), hne⟩
          have hnz : wt.IsNonZero := by
            intro hz
            apply hij; apply Subtype.ext; apply Subtype.ext; ext x
            have : i.1.1 x + -(j.1.1 x) = 0 := congrFun hz.eq x
            linear_combination this
          let γ : h.root := ⟨wt, by simpa [LieSubalgebra.root] using hnz⟩
          have hrange : (IsKilling.rootSystem h).root i.1 -
              (IsKilling.rootSystem h).root j.1 ∈
              Set.range (IsKilling.rootSystem h).root :=
            ⟨γ, by ext x; simp [γ, wt, sub_eq_add_neg]⟩
          exact B.sub_notMem_range_root i.2 j.2 hrange
        rwa [hbot, LieSubmodule.mem_bot] at hmem
      have hcomm_pow : ∀ n : ℕ,
          UniversalEnvelopingAlgebra.ι ℂ y •
            ((UniversalEnvelopingAlgebra.ι ℂ fj ^ n) • v) = 0 := by
        intro n; induction n with
        | zero =>
          simpa using hpos y (Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem (by rw [hΨ]; exact B.isPos_of_mem_support i.2) hy))
        | succ n ih =>
          rw [pow_succ', mul_smul, ← mul_smul, iota_lie_eq, hlie0, map_zero, add_zero,
            mul_smul, ih, smul_zero]
      exact hcomm_pow (k + 1)

/-- Polynomial Zariski-density: a polynomial vanishing whenever `z q₀ ∈ ℕ_{≥ 1}` is zero. -/
lemma mvPoly_eq_zero_of_nat_pos {r : ℕ} (q₀ : Fin r) (P : MvPolynomial (Fin r) ℂ)
    (hzero : ∀ z : Fin r → ℂ, (∃ k : ℕ, z q₀ = ((k + 1 : ℕ) : ℂ)) →
      MvPolynomial.eval z P = 0) : P = 0 := by
  classical
  have hrec : ∀ (s : Finset (Fin r)) (Q : MvPolynomial (Fin r) ℂ),
      (∀ q ∉ s, q ∉ Q.vars) →
      (∀ z : Fin r → ℂ, (∀ q ∈ s, ∃ k : ℕ, z q = ((k + 1 : ℕ) : ℂ)) →
        MvPolynomial.eval z Q = 0) → Q = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro Q hvars hz
      have hC : Q = MvPolynomial.C (Q.coeff 0) := by
        conv_lhs => rw [Q.as_sum]
        have hsub : Q.support ⊆ {0} := by
          intro m hm
          rw [Finset.mem_singleton]
          ext q
          by_contra hne
          have hqv : q ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support q).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
          exact hvars q (Finset.notMem_empty q) hqv
        rw [Finset.sum_subset hsub (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]),
          Finset.sum_singleton, MvPolynomial.monomial_zero']
      have h0 := hz 0 (by simp)
      rw [hC, MvPolynomial.eval_C] at h0
      rw [hC, h0, map_zero]
    | insert a s has ih =>
      intro Q hvars hz
      let d := Q.degreeOf a
      let coeffPoly : ℕ → MvPolynomial (Fin r) ℂ := fun e =>
        ∑ m ∈ Q.support.filter (fun m => m a = e),
          MvPolynomial.monomial (m.update a 0) (Q.coeff m)
      have hcv : ∀ (e : ℕ) (q : Fin r), q ∉ s → q ∉ (coeffPoly e).vars := by
        intro e q hqs hqv
        rcases (MvPolynomial.mem_vars_iff_mem_support q).mp hqv with ⟨m', hm', hqm'⟩
        have hqm'_ne : m' q ≠ 0 := Finsupp.mem_support_iff.mp hqm'
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm') with ⟨m, hm, hm's⟩
        have heqm : m' = m.update a 0 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm's)
        subst heqm
        by_cases hqa : q = a
        · subst hqa; simp at hqm'_ne
        · simp [hqa] at hqm'_ne
          have hqm : m ∈ Q.support := (Finset.mem_filter.mp hm).1
          exact hvars q (by simp [Finset.mem_insert, hqa, hqs])
            ((MvPolynomial.mem_vars_iff_mem_support q).mpr ⟨m, hqm, Finsupp.mem_support_iff.mpr hqm'_ne⟩)
      have hQ_decomp : Q = ∑ e ∈ Finset.range (d + 1),
          coeffPoly e * (MvPolynomial.X a) ^ e := by
        conv_lhs => rw [Q.as_sum]
        have hpart : ∀ m ∈ Q.support, m a ∈ Finset.range (d + 1) := fun m hm =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf a hm))
        rw [← Finset.sum_fiberwise_of_maps_to hpart]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [coeffPoly, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hma : m a = e := (Finset.mem_filter.mp hm).2
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin r) ℂ) ^ e =
            MvPolynomial.monomial (Finsupp.single a e) 1 := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_single_index (by simp)]
        rw [hXa, MvPolynomial.monomial_mul, mul_one]
        refine congrArg (fun k => MvPolynomial.monomial k (Q.coeff m)) ?_
        ext q
        by_cases hqa : q = a
        · subst hqa; simp [hma]
        · simp [hqa]
      have hce0 : ∀ e ∈ Finset.range (d + 1), coeffPoly e = 0 := by
        intro e he
        refine ih (coeffPoly e) (hcv e) fun z hzs => ?_
        let p1 : Polynomial ℂ := ∑ e' ∈ Finset.range (d + 1),
          Polynomial.monomial e' (MvPolynomial.eval z (coeffPoly e'))
        have hp1_root : ∀ k : ℕ, Polynomial.eval ((k + 1 : ℕ) : ℂ) p1 = 0 := by
          intro k
          let z' : Fin r → ℂ := Function.update z a ((k + 1 : ℕ) : ℂ)
          have hz' : MvPolynomial.eval z' Q = 0 := by
            apply hz z'
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · exact ⟨k, by simp [z']⟩
            · have hqa : q ≠ a := fun h1 => has (h1 ▸ hqs)
              simpa [z', hqa] using hzs q hqs
          have heval_c : ∀ e', MvPolynomial.eval z' (coeffPoly e') =
              MvPolynomial.eval z (coeffPoly e') := by
            intro e'
            simp only [coeffPoly, map_sum, MvPolynomial.eval_monomial]
            refine Finset.sum_congr rfl fun m _ => ?_
            congr 1
            refine Finsupp.prod_congr fun q hqm => ?_
            have hqa : q ≠ a := by
              intro h1; subst h1; simp at hqm
            simp [z', hqa]
          conv_lhs at hz' => rw [hQ_decomp]
          simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, heval_c] at hz'
          simpa [p1, Polynomial.eval_finsetSum, Polynomial.eval_monomial, z'] using hz'
        have hp1_zero : p1 = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot p1
          let f : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ)
          have hf : Function.Injective f := fun k₁ k₂ h12 => by
            have : k₁ + 1 = k₂ + 1 := Nat.cast_injective h12
            omega
          exact (Set.infinite_range_of_injective hf).mono (by
            rintro _ ⟨k, rfl⟩; exact hp1_root k)
        have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff e) hp1_zero
        simp only [p1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
        simpa [he] using hcoeff
      rw [hQ_decomp]
      exact Finset.sum_eq_zero fun e he => by rw [hce0 e he, zero_mul]
  exact hrec Finset.univ P (fun q hq => absurd (Finset.mem_univ q) hq)
    (fun z hz => hzero z (hz q₀ (Finset.mem_univ q₀)))

/-- Harish-Chandra central characters are Weyl-invariant: `χ_{w λ}(D) = χ_λ(D)`. -/
lemma harishChandraChar_weyl_inv (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (D : EnvCenter g) (w : weylGroup B) (lam : Module.Dual ℂ h) :
    harishChandraChar g h Ψ (w.1 lam) D = harishChandraChar g h Ψ lam D := by
  let T := mkTriData B
  have hrefl : ∀ (j : B.support) (l : Module.Dual ℂ h),
      harishChandraChar g h Ψ (simpleRefl B j l) D = harishChandraChar g h Ψ l D := by
    intro j
    obtain ⟨hj, ej, fj, ht, hej, hfj⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (LieSubalgebra.isNonZero_coe_root j.1)
    let p₀ : Fin T.m := T.posRoot.symm ⟨j.1, B.isPos_of_mem_support j.2⟩
    have hp₀ : (T.posRoot p₀).1 = j.1 := by simp [p₀]
    have hfj_span : ∃ cf : ℂ, cf ≠ 0 ∧ fj = cf • T.F p₀ := by
      have hfr : Module.finrank ℂ (genWeightSpace g (-((T.posRoot p₀).1.1 : h → ℂ))) = 1 :=
        IsKilling.finrank_rootSpace_eq_one (-((T.posRoot p₀).1.1))
          (LieSubalgebra.isNonZero_coe_root (T.posRoot p₀).1).neg
      have hsp : Submodule.span ℂ ({T.F p₀} : Set g) =
          (genWeightSpace g (-((T.posRoot p₀).1.1 : h → ℂ))).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (T.hF_mem p₀))
          (by rw [finrank_span_singleton (T.hF_ne p₀)]; exact hfr.symm)
      have hfj' : fj ∈ (genWeightSpace g (-((T.posRoot p₀).1.1 : h → ℂ))).toSubmodule := by
        rwa [hp₀]
      have hfj'' : fj ∈ Submodule.span ℂ ({T.F p₀} : Set g) := by rw [hsp]; exact hfj'
      rcases Submodule.mem_span_singleton.mp hfj'' with ⟨cf, hcf⟩
      refine ⟨cf, ?_, hcf.symm⟩
      intro h0; apply ht.f_ne_zero; rw [← hcf, h0, zero_smul]
    rcases hfj_span with ⟨cf, hcf_ne, hfj_eq⟩
    have hnat : ∀ (l : Module.Dual ℂ h) (k : ℕ),
        l (IsKilling.coroot j.1.1) = ((k + 1 : ℕ) : ℂ) →
        harishChandraChar g h Ψ (simpleRefl B j l) D = harishChandraChar g h Ψ l D := by
      intro l k hlk
      let mu := l - halfSumPosRoots g h Ψ
      have hmu_j : mu (IsKilling.coroot j.1.1) = (k : ℂ) := by
        simp only [mu, LinearMap.sub_apply, hlk, halfSumPosRoots_apply_coroot B hΨ j,
          Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      let v : Verma (g := g) (h := h) (Ψ := Ψ) mu := vermaGen mu
      let wv : Verma (g := g) (h := h) (Ψ := Ψ) mu :=
        (UniversalEnvelopingAlgebra.ι ℂ fj ^ (k + 1)) • v
      have hwv_ne : wv ≠ 0 := by
        have hmon : T.monF (Finsupp.single p₀ (k + 1)) =
            UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) ^ (k + 1) := by
          unfold TriData.monF
          have haux : ∀ l' : List (Fin T.m), l'.Nodup → p₀ ∈ l' →
              (l'.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^
                (Finsupp.single p₀ (k + 1) : Fin T.m →₀ ℕ) p)).prod =
              UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) ^ (k + 1) := by
            intro l' hnd hm; induction l' with
            | nil => cases hm
            | cons a l' ih =>
              rw [List.nodup_cons] at hnd
              rcases List.mem_cons.mp hm with rfl | hm'
              · have ht1 : (l'.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^
                    (Finsupp.single p₀ (k + 1) : Fin T.m →₀ ℕ) p)).prod = 1 := by
                  have h1 : l'.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.F p) ^
                      (Finsupp.single p₀ (k + 1) : Fin T.m →₀ ℕ) p) =
                      l'.map (fun _ => (1 : EnvAlg g)) :=
                    List.map_congr_left fun p hp => by
                      have hne : p ≠ p₀ := fun h2 => hnd.1 (h2 ▸ hp)
                      rw [Finsupp.single_eq_of_ne hne, pow_zero]
                  rw [h1]; simp
                rw [List.map_cons, List.prod_cons, ht1, mul_one, Finsupp.single_eq_same]
              · have hne : a ≠ p₀ := fun h2 => hnd.1 (h2 ▸ hm')
                rw [List.map_cons, List.prod_cons, Finsupp.single_eq_of_ne hne,
                  pow_zero, one_mul, ih hnd.2 hm']
          exact haux (List.finRange T.m) (List.nodup_finRange T.m) (List.mem_finRange p₀)
        have hwv_eq : wv = (cf ^ (k + 1)) •
            (Submodule.Quotient.mk (T.monF (Finsupp.single p₀ (k + 1))) :
              Verma (g := g) (h := h) (Ψ := Ψ) mu) := by
          simp only [wv, v, vermaGen, hfj_eq, map_smul, smul_pow, hmon]
          change Submodule.Quotient.mk
              ((cf ^ (k + 1) • UniversalEnvelopingAlgebra.ι ℂ (T.F p₀) ^ (k + 1)) * 1) = _
          rw [mul_one]; rfl
        rw [hwv_eq]
        exact smul_ne_zero (pow_ne_zero _ hcf_ne)
          ((T.verma_monF_linearIndependent hΨ mu).ne_zero _)
      rcases sl2_verma_singular B hΨ mu v (verma_cartan_act mu)
        (fun _ hy => verma_pos_act mu hy) j k hmu_j ht hej hfj with ⟨hw_cart, hw_pos⟩
      have hD_wv1 : D.1 • wv =
          evalWeight g h (simpleRefl B j l - halfSumPosRoots g h Ψ) (T.hcProj D.1) • wv := by
        have hwt_eq : mu - ((k + 1 : ℕ) : ℂ) • (j.1.1 : Module.Dual ℂ h) =
            simpleRefl B j l - halfSumPosRoots g h Ψ := by
          simp only [mu, simpleRefl_apply, hlk]; abel
        rw [← hwt_eq]
        exact T.center_act_hw hΨ D _ wv hw_cart hw_pos
      have hD_wv2 : D.1 • wv = evalWeight g h mu (T.hcProj D.1) • wv := by
        have hDv : D.1 • v = evalWeight g h mu (T.hcProj D.1) • v :=
          T.center_act_hw hΨ D mu v (verma_cartan_act mu) (fun _ hy => verma_pos_act mu hy)
        have hcomm : D.1 * (UniversalEnvelopingAlgebra.ι ℂ fj ^ (k + 1)) =
            (UniversalEnvelopingAlgebra.ι ℂ fj ^ (k + 1)) * D.1 :=
          (Subalgebra.mem_center_iff.mp D.2 _).symm
        simp only [wv]
        rw [← mul_smul, hcomm, mul_smul, hDv, ← algebraMap_smul (EnvAlg g),
          ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]
      have heq_smul := hD_wv1.symm.trans hD_wv2
      rw [← sub_eq_zero, ← sub_smul] at heq_smul
      have hsc := sub_eq_zero.mp ((smul_eq_zero.mp heq_smul).resolve_right hwv_ne)
      rw [T.harishChandraChar_eq hΨ, T.harishChandraChar_eq hΨ]
      exact hsc
    let P := T.hcPoly hΨ D.1
    let sPoly : Fin T.r → MvPolynomial (Fin T.r) ℂ := fun q =>
      MvPolynomial.X q -
        MvPolynomial.C (j.1.1 (T.bH q)) * MvPolynomial.X (T.simpIdx.symm j)
    let Q : MvPolynomial (Fin T.r) ℂ := MvPolynomial.aeval sPoly P - P
    have hQ_eval : ∀ l : Module.Dual ℂ h,
        MvPolynomial.eval (fun q => l (T.bH q)) Q =
          harishChandraChar g h Ψ (simpleRefl B j l) D -
            harishChandraChar g h Ψ l D := by
      intro l
      rw [show Q = MvPolynomial.aeval sPoly P - P from rfl, map_sub, T.eval_hcPoly hΨ l D]
      congr 1
      have hcomp : (MvPolynomial.aeval (fun q => l (T.bH q))).comp (MvPolynomial.aeval sPoly) =
          MvPolynomial.aeval (fun q => simpleRefl B j l (T.bH q)) := by
        apply MvPolynomial.algHom_ext
        intro q
        simp only [AlgHom.comp_apply, sPoly, MvPolynomial.aeval_X, map_sub, map_mul,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          simpleRefl_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Weight.toLinear_apply, smul_eq_mul]
        have hbh : T.bH (T.simpIdx.symm j) = IsKilling.coroot j.1.1 := by
          rw [T.bH_apply, Equiv.apply_symm_apply]
        rw [hbh, mul_comm]
      have hcp : MvPolynomial.eval (fun q => l (T.bH q)) (MvPolynomial.aeval sPoly P) =
          MvPolynomial.eval (fun q => simpleRefl B j l (T.bH q)) P := AlgHom.congr_fun hcomp P
      exact hcp.trans (T.eval_hcPoly hΨ (simpleRefl B j l) D)
    have hQ0 : Q = 0 := by
      refine mvPoly_eq_zero_of_nat_pos (T.simpIdx.symm j) Q fun z ⟨k, hk⟩ => ?_
      let l : Module.Dual ℂ h := T.bH.constr ℂ z
      have hl : ∀ q : Fin T.r, l (T.bH q) = z q := fun q => T.bH.constr_basis ℂ z q
      have hlj : l (IsKilling.coroot j.1.1) = ((k + 1 : ℕ) : ℂ) := by
        have := hl (T.simpIdx.symm j)
        simpa [TriData.bH_apply, hk] using this
      have heq_z : (fun q => l (T.bH q)) = z := funext hl
      rw [← heq_z, hQ_eval l, hnat l k hlj, sub_self]
    intro l
    have h0 := hQ_eval l
    rw [hQ0, map_zero] at h0
    exact sub_eq_zero.mp h0.symm
  refine Subgroup.closure_induction
    (fun _ hx l => by rcases hx with ⟨j, rfl⟩; exact hrefl j l)
    (fun _ => rfl)
    (fun u v _ _ hu hv l => (hu (v l)).trans (hv l))
    (fun u _ hu l => by simpa using (hu (u⁻¹ l)).symm)
    w.2 lam

/-- Weight subspace `M_ν = {v ∈ M | ∀ x ∈ h, ι x • v = ν x • v}` of a `U(g)`-module `M`. -/
noncomputable def modWtSpace (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (EnvAlg g) M]
    [IsScalarTower ℂ (EnvAlg g) M] (nu : Module.Dual ℂ h) : Submodule ℂ M where
  carrier := {v | ∀ x : h, UniversalEnvelopingAlgebra.ι ℂ (x : g) • v = nu x • v}
  add_mem' := fun {a b} ha hb x => by rw [smul_add, ha x, hb x, smul_add]
  zero_mem' := fun _ => by simp
  smul_mem' := fun c a ha x => by
    change UniversalEnvelopingAlgebra.ι ℂ (x : g) • (c • a) = nu x • (c • a)
    rw [← algebraMap_smul (EnvAlg g) c, ← mul_smul, ← Algebra.commutes, mul_smul,
      algebraMap_smul, ha x, smul_comm c (nu x) a, algebraMap_smul]

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] [h.IsCartanSubalgebra] in
/-- Weight-space projection along finite sums: if `∑_{ν ∈ s} v_ν ∈ N` for a `U(g)`-submodule `N`,
then every `v_ν ∈ N`. -/
lemma mem_of_sum_modWtSpace {M : Type u} [AddCommGroup M] [Module ℂ M] [Module (EnvAlg g) M]
    [IsScalarTower ℂ (EnvAlg g) M]
    (N : Submodule (EnvAlg g) M) :
    ∀ (s : Finset (Module.Dual ℂ h)) (v : Module.Dual ℂ h → M),
      (∀ nu ∈ s, v nu ∈ modWtSpace (g := g) (h := h) M nu) →
      ∑ nu ∈ s, v nu ∈ N →
      ∀ nu ∈ s, v nu ∈ N := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ h; cases h
  | insert nu₀ s hnot ih =>
    intro v hv hsum nu hnu
    have hkill_one : ∀ nu₁ ∈ s, v nu₁ ∈ N := by
      -- Apply `(ι x - nu₀ x)` for each choice separating `nu₁` from `nu₀`, then use `ih`!
      intro nu₁ hnu₁
      have hne : nu₁ ≠ nu₀ := fun h1 => hnot (h1 ▸ hnu₁)
      have hex : ∃ x : h, nu₁ x ≠ nu₀ x := by
        by_contra! hall; exact hne (LinearMap.ext hall)
      rcases hex with ⟨x, hx⟩
      let op : EnvAlg g :=
        UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (EnvAlg g) (nu₀ x)
      have hop : op • (∑ a ∈ insert nu₀ s, v a) ∈ N := N.smul_mem op hsum
      have hop_wt : ∀ a ∈ insert nu₀ s, op • v a = (a x - nu₀ x) • v a := by
        intro a ha
        simp only [op, sub_smul, hv a ha x, algebraMap_smul]
      rw [Finset.smul_sum, Finset.sum_insert hnot, hop_wt nu₀ (Finset.mem_insert_self _ _),
        sub_self, zero_smul, zero_add] at hop
      have hop' : ∑ a ∈ s, (a x - nu₀ x) • v a ∈ N := by
        convert hop using 2 with a ha
        exact (hop_wt a (Finset.mem_insert_of_mem ha)).symm
      have hmem1 : (nu₁ x - nu₀ x) • v nu₁ ∈ N :=
        ih (fun a => (a x - nu₀ x) • v a)
          (fun a ha => Submodule.smul_mem _ _ (hv a (Finset.mem_insert_of_mem ha)))
          hop' nu₁ hnu₁
      have hinv : (nu₁ x - nu₀ x)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx)
      have hsc := N.smul_mem (algebraMap ℂ (EnvAlg g) (nu₁ x - nu₀ x)⁻¹) hmem1
      rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hx), one_smul] at hsc
    rcases Finset.mem_insert.mp hnu with rfl | hnus
    · rw [Finset.sum_insert hnot] at hsum
      have hs_in : ∑ a ∈ s, v a ∈ N := N.sum_mem fun a ha => hkill_one a ha
      simpa using N.sub_mem hsum hs_in
    · exact hkill_one nu hnus

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] [h.IsCartanSubalgebra] in
lemma modWtSpace_iSupIndep (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (EnvAlg g) M]
    [IsScalarTower ℂ (EnvAlg g) M] :
    iSupIndep (modWtSpace (g := g) (h := h) M) := by
  rw [iSupIndep_def]
  intro nu₀
  rw [disjoint_iff]
  ext z
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hz₀, hz_sup⟩ => ?_, fun h0 => by subst h0; simp⟩
  rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hz_sup with ⟨f, hf_mem, hf_sum⟩
  classical
  have hnot : nu₀ ∉ f.support := by
    intro hm
    have h1 := hf_mem nu₀
    have hbot : (⨆ (_ : nu₀ ≠ nu₀), modWtSpace (g := g) (h := h) M nu₀) = ⊥ := by simp
    rw [hbot, Submodule.mem_bot] at h1
    exact (Finsupp.mem_support_iff.mp hm) h1
  let v : Module.Dual ℂ h → M := fun a => if a = nu₀ then -z else f a
  have hsum0 : ∑ a ∈ insert nu₀ f.support, v a = 0 := by
    rw [Finset.sum_insert hnot]
    simp only [v, if_true]
    have hrest : ∑ a ∈ f.support, (if a = nu₀ then -z else f a) = z := by
      rw [← hf_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ nu₀ := fun h1 => hnot (h1 ▸ ha)
      simp [hne]
    rw [hrest, neg_add_cancel]
  have hv_wt : ∀ a ∈ insert nu₀ f.support, v a ∈ modWtSpace (g := g) (h := h) M a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | has
    · simp only [v, if_true]; exact Submodule.neg_mem _ hz₀
    · have hne : a ≠ nu₀ := fun h1 => hnot (h1 ▸ has)
      simp only [v, if_neg hne]
      have h1 := hf_mem a
      simpa [hne] using h1
  have hmem := mem_of_sum_modWtSpace (g := g) (h := h) (⊥ : Submodule (EnvAlg g) M)
    (insert nu₀ f.support) v hv_wt (by simp [hsum0]) nu₀ (Finset.mem_insert_self _ _)
  simpa [v] using hmem

/-- Weight of `T.monF I • v_μ`, namely `μ - ∑ p, I p • α_p`. -/
noncomputable def TriData.vermaWt {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (mu : Module.Dual ℂ h) (I : Fin T.m →₀ ℕ) : Module.Dual ℂ h :=
  mu - ∑ p : Fin T.m, (I p : ℂ) • ((T.posRoot p).1.1 : Module.Dual ℂ h)

lemma TriData.monF_mem_modWtSpace {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (mu : Module.Dual ℂ h) (I : Fin T.m →₀ ℕ) :
    (Submodule.Quotient.mk (T.monF I) : Verma (g := g) (h := h) (Ψ := Ψ) mu) ∈
      modWtSpace (g := g) (h := h) (Verma (g := g) (h := h) (Ψ := Ψ) mu) (T.vermaWt mu I) := by
  intro x
  let M := T.joinIdx I 0 0
  have hfac : T.monF I = pbwMon T.triBasis M := by
    rw [T.pbwMon_factor M, T.partF_join, T.partH_join, T.partE_join, pbwMon_zero, map_one,
      T.monE_zero, mul_one, mul_one]
  have hcomm := ad_cartan_pbwMon T x M
  rw [T.partF_join, T.partE_join, ← hfac] at hcomm
  have hmul : UniversalEnvelopingAlgebra.ι ℂ (x : g) * T.monF I =
      T.monF I * UniversalEnvelopingAlgebra.ι ℂ (x : g) +
        (∑ p : Fin T.m, -((I p : ℂ) * (T.posRoot p).1.1 x)) • T.monF I := by
    rw [← sub_eq_iff_eq_add', hcomm]
    simp
  have hmk : (Submodule.Quotient.mk (T.monF I) : Verma (g := g) (h := h) (Ψ := Ψ) mu) =
      T.monF I • vermaGen (g := g) (h := h) (Ψ := Ψ) mu := by
    change Submodule.Quotient.mk (T.monF I) = Submodule.Quotient.mk (T.monF I * 1)
    rw [mul_one]
  rw [hmk]
  rw [← mul_smul, hmul, add_smul, mul_smul, verma_cartan_act,
    ← algebraMap_smul (EnvAlg g) (mu x), ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul, smul_assoc, ← add_smul]
  congr 1
  simp [vermaWt, smul_eq_mul, sub_eq_add_neg]

lemma TriData.vermaWt_domLe {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (mu : Module.Dual ℂ h) (I : Fin T.m →₀ ℕ) :
    domLe B (T.vermaWt mu I) mu ∧ (T.vermaWt mu I = mu ↔ I = 0) := by
  have hpos_exp : ∀ p : Fin T.m, ∃ c : B.support → ℕ,
      (0 < ∑ j : B.support, c j) ∧
      ((T.posRoot p).1.1 : Module.Dual ℂ h) =
        ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
    intro p
    rcases B.exists_root_eq_sum_nat_or_neg (T.posRoot p).1 with ⟨a, _, ha | ha⟩
    · refine ⟨fun j => a j.1, ?_, ?_⟩
      · have heq : (IsKilling.rootSystem h).root (T.posRoot p).1 =
            ∑ j ∈ B.support, (a j : ℤ) • (IsKilling.rootSystem h).root j := by simpa using ha
        have hpos : 0 < B.height (T.posRoot p).1 := (T.posRoot p).2
        rw [B.height_eq_sum heq, ← Finset.sum_attach (s := B.support)] at hpos
        exact_mod_cast hpos
      · have h1 : (IsKilling.rootSystem h).root (T.posRoot p).1 =
            ∑ j ∈ B.support, a j • (j.1 : Module.Dual ℂ h) := ha
        rw [← Finset.sum_attach (s := B.support)] at h1
        simpa [Nat.cast_smul_eq_nsmul] using h1
    · exfalso
      have heq : (IsKilling.rootSystem h).root (T.posRoot p).1 =
          ∑ j ∈ B.support, (-(a j : ℤ)) • (IsKilling.rootSystem h).root j := by
        rw [ha, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp
      have hht : B.height (T.posRoot p).1 ≤ 0 := by
        rw [B.height_eq_sum heq]; exact Finset.sum_nonpos fun _ _ => by omega
      have : 0 < B.height (T.posRoot p).1 := (T.posRoot p).2
      omega
  choose cf hcf_pos hcf_eq using hpos_exp
  have hdiff : mu - T.vermaWt mu I =
      ∑ j : B.support, ((∑ p : Fin T.m, I p * cf p j : ℕ) : ℂ) •
        (j.1.1 : Module.Dual ℂ h) := by
    simp only [vermaWt, sub_sub_cancel]
    simp_rw [hcf_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [← Finset.sum_smul, Nat.cast_sum, Nat.cast_mul]
  refine ⟨⟨fun j => ∑ p : Fin T.m, I p * cf p j, hdiff⟩, ⟨fun heq => ?_, fun h0 => ?_⟩⟩
  · rw [heq, sub_self] at hdiff
    have h0 : ∑ j : B.support,
        ((∑ p : Fin T.m, I p * cf p j : ℕ) : ℂ) • B.toWeightBasis j = 0 := by
      simpa [B.toWeightBasis_apply] using hdiff.symm
    have hall := Fintype.linearIndependent_iff.mp B.toWeightBasis.linearIndependent _ h0
    have htot : ∑ p : Fin T.m, I p * (∑ j : B.support, cf p j) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => Nat.cast_eq_zero.mp (hall j)
    ext p
    have hle := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans htot.le
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right (ne_of_gt (hcf_pos p))
  · subst h0; simp [vermaWt]

lemma TriData.vermaWt_fiber_finite {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (mu nu : Module.Dual ℂ h) :
    {I : Fin T.m →₀ ℕ | T.vermaWt mu I = nu}.Finite := by
  by_cases hex : ∃ I₀ : Fin T.m →₀ ℕ, T.vermaWt mu I₀ = nu
  · rcases hex with ⟨I₀, rfl⟩
    rcases (T.vermaWt_domLe mu I₀).1 with ⟨c₀, hc₀⟩
    let H : ℕ := ∑ j : B.support, c₀ j
    let box : Set (Fin T.m → ℕ) := Set.pi Set.univ (fun _ => Set.Iic H)
    have hfin : box.Finite := Set.Finite.pi fun _ => Set.finite_Iic H
    refine (hfin.image (Finsupp.equivFunOnFinite.symm)).subset ?_
    intro I hI
    refine ⟨fun p => I p, fun p _ => ?_, by simp⟩
    have hpos_exp : ∀ p' : Fin T.m, ∃ c : B.support → ℕ,
        (0 < ∑ j : B.support, c j) ∧
        ((T.posRoot p').1.1 : Module.Dual ℂ h) =
          ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
      intro p'
      rcases B.exists_root_eq_sum_nat_or_neg (T.posRoot p').1 with ⟨a, _, ha | ha⟩
      · refine ⟨fun j => a j.1, ?_, ?_⟩
        · have heq : (IsKilling.rootSystem h).root (T.posRoot p').1 =
              ∑ j ∈ B.support, (a j : ℤ) • (IsKilling.rootSystem h).root j := by simpa using ha
          have hpos : 0 < B.height (T.posRoot p').1 := (T.posRoot p').2
          rw [B.height_eq_sum heq, ← Finset.sum_attach (s := B.support)] at hpos
          exact_mod_cast hpos
        · have h1 : (IsKilling.rootSystem h).root (T.posRoot p').1 =
              ∑ j ∈ B.support, a j • (j.1 : Module.Dual ℂ h) := ha
          rw [← Finset.sum_attach (s := B.support)] at h1
          simpa [Nat.cast_smul_eq_nsmul] using h1
      · exfalso
        have heq : (IsKilling.rootSystem h).root (T.posRoot p').1 =
            ∑ j ∈ B.support, (-(a j : ℤ)) • (IsKilling.rootSystem h).root j := by
          rw [ha, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp
        have hht : B.height (T.posRoot p').1 ≤ 0 := by
          rw [B.height_eq_sum heq]; exact Finset.sum_nonpos fun _ _ => by omega
        have : 0 < B.height (T.posRoot p').1 := (T.posRoot p').2
        omega
    choose cf hcf_pos hcf_eq using hpos_exp
    have hdiff : mu - T.vermaWt mu I =
        ∑ j : B.support, ((∑ p' : Fin T.m, I p' * cf p' j : ℕ) : ℂ) •
          (j.1.1 : Module.Dual ℂ h) := by
      simp only [vermaWt, sub_sub_cancel]
      simp_rw [hcf_eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by simp [← Finset.sum_smul, Nat.cast_sum, Nat.cast_mul]
    have hIeq : T.vermaWt mu I = T.vermaWt mu I₀ := hI
    rw [hIeq] at hdiff
    have hht := domHeight_eq_of_sum B ⟨c₀, hc₀⟩ _ hdiff
    have hht0 := domHeight_eq_of_sum B ⟨c₀, hc₀⟩ c₀ hc₀
    have hsum_eq : ∑ j : B.support, ∑ p' : Fin T.m, I p' * cf p' j = H :=
      hht.symm.trans hht0
    rw [Finset.sum_comm] at hsum_eq
    have hle1 : I p * ∑ j : B.support, cf p j ≤ H := by
      rw [Finset.mul_sum]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans hsum_eq.le
    have hpos_p : 1 ≤ ∑ j : B.support, cf p j := hcf_pos p
    exact (Nat.le_mul_of_pos_right (I p) hpos_p).trans hle1
  · push Not at hex
    have hemp : {I : Fin T.m →₀ ℕ | T.vermaWt mu I = nu} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hex
    rw [hemp]; exact Set.finite_empty

/-- Maximal proper `U(g)`-submodule `J(μ) = ⨆_{N ≠ ⊤} N` of `Verma μ`. -/
noncomputable def maxVermaSub {Ψ : Set h.root} (mu : Module.Dual ℂ h) :
    Submodule (EnvAlg g) (Verma (g := g) (h := h) (Ψ := Ψ) mu) :=
  sSup {N | N ≠ ⊤}

/-- The simple highest-weight module `L(μ) = Verma μ ⧸ maxVermaSub μ`. -/
abbrev SimpleHW {Ψ : Set h.root} (mu : Module.Dual ℂ h) : Type u :=
  Verma (g := g) (h := h) (Ψ := Ψ) mu ⧸ maxVermaSub (g := g) (h := h) (Ψ := Ψ) mu

/-- Truncated exponential of a locally nilpotent linear operator over `ℂ`. -/
noncomputable def lnilExp {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (hA : ∀ v : V, ∃ N : ℕ, (A ^ N) v = 0) : V →ₗ[ℂ] V := by
  have hpow_ge : ∀ (v : V) {N n : ℕ}, (A ^ N) v = 0 → N ≤ n → (A ^ n) v = 0 := by
    intro v N n hN hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, pow_add, Module.End.mul_apply, hN, map_zero]
  have hrange_eq : ∀ (v : V) {N₁ N₂ : ℕ}, (A ^ N₁) v = 0 → (A ^ N₂) v = 0 →
      ∑ n ∈ Finset.range N₁, ((n.factorial : ℂ)⁻¹) • (A ^ n) v =
      ∑ n ∈ Finset.range N₂, ((n.factorial : ℂ)⁻¹) • (A ^ n) v := by
    intro v N₁ N₂ h₁ h₂
    have hle : ∀ {a b : ℕ}, a ≤ b → (A ^ a) v = 0 →
        ∑ n ∈ Finset.range a, ((n.factorial : ℂ)⁻¹) • (A ^ n) v =
        ∑ n ∈ Finset.range b, ((n.factorial : ℂ)⁻¹) • (A ^ n) v := fun {a b} hab ha =>
      Finset.sum_subset (Finset.range_mono hab) fun n _ hna => by
        rw [hpow_ge v ha (not_lt.mp (Finset.mem_range.not.mp hna)), smul_zero]
    exact (hle (Nat.le_max_left N₁ N₂) h₁).trans (hle (Nat.le_max_right N₁ N₂) h₂).symm
  exact
    { toFun := fun v =>
        ∑ n ∈ Finset.range (Classical.choose (hA v)), ((n.factorial : ℂ)⁻¹) • (A ^ n) v
      map_add' := fun v₁ v₂ => by
        let N := max (Classical.choose (hA (v₁ + v₂)))
          (max (Classical.choose (hA v₁)) (Classical.choose (hA v₂)))
        have h1 : (A ^ N) v₁ = 0 :=
          hpow_ge v₁ (Classical.choose_spec (hA v₁))
            ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
        have h2 : (A ^ N) v₂ = 0 :=
          hpow_ge v₂ (Classical.choose_spec (hA v₂))
            ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
        have h12 : (A ^ N) (v₁ + v₂) = 0 := by rw [map_add, h1, h2, add_zero]
        rw [hrange_eq (v₁ + v₂) (Classical.choose_spec (hA (v₁ + v₂))) h12,
          hrange_eq v₁ (Classical.choose_spec (hA v₁)) h1,
          hrange_eq v₂ (Classical.choose_spec (hA v₂)) h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by rw [map_add, smul_add]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        have hc : (A ^ Classical.choose (hA v)) (c • v) = 0 := by
          rw [map_smul, Classical.choose_spec (hA v), smul_zero]
        rw [hrange_eq (c • v) (Classical.choose_spec (hA (c • v))) hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [map_smul, smul_comm] }

lemma lnilExp_eq_range {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (hA : ∀ v : V, ∃ N : ℕ, (A ^ N) v = 0)
    (v : V) {N : ℕ} (hN : (A ^ N) v = 0) :
    lnilExp A hA v = ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (A ^ n) v := by
  have hpow_ge : ∀ {M n : ℕ}, (A ^ M) v = 0 → M ≤ n → (A ^ n) v = 0 := by
    intro M n hM hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, pow_add, Module.End.mul_apply, hM, map_zero]
  have hle : ∀ {a b : ℕ}, a ≤ b → (A ^ a) v = 0 →
      ∑ n ∈ Finset.range a, ((n.factorial : ℂ)⁻¹) • (A ^ n) v =
      ∑ n ∈ Finset.range b, ((n.factorial : ℂ)⁻¹) • (A ^ n) v := fun {a b} hab ha =>
    Finset.sum_subset (Finset.range_mono hab) fun n _ hna => by
      rw [hpow_ge ha (not_lt.mp (Finset.mem_range.not.mp hna)), smul_zero]
  let N₀ := Classical.choose (hA v)
  change ∑ n ∈ Finset.range N₀, ((n.factorial : ℂ)⁻¹) • (A ^ n) v = _
  exact (hle (Nat.le_max_left N₀ N) (Classical.choose_spec (hA v))).trans
    (hle (Nat.le_max_right N₀ N) hN).symm

lemma lnilExp_injective {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (hA : ∀ v : V, ∃ N : ℕ, (A ^ N) v = 0) :
    Function.Injective (lnilExp A hA) := by
  have hneg : ∀ v : V, ∃ N : ℕ, ((-A) ^ N) v = 0 := fun v => by
    rcases hA v with ⟨N, hN⟩
    exact ⟨N, by rw [← neg_one_smul ℂ A, smul_pow, LinearMap.smul_apply, hN, smul_zero]⟩
  have hleft : ∀ v : V, lnilExp (-A) hneg (lnilExp A hA v) = v := by
    intro v
    rcases hA v with ⟨N, hN⟩
    have hpow_ge : ∀ {n : ℕ}, N ≤ n → (A ^ n) v = 0 := fun {n} hle => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_comm, pow_add, Module.End.mul_apply, hN, map_zero]
    rw [lnilExp_eq_range A hA v hN, map_sum]
    have hterm : ∀ b ∈ Finset.range N,
        lnilExp (-A) hneg (((b.factorial : ℂ)⁻¹) • (A ^ b) v) =
          ∑ a ∈ Finset.range N,
            ((-1 : ℂ) ^ a * (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) • (A ^ (a + b)) v := by
      intro b _
      rw [map_smul, lnilExp_eq_range (-A) hneg ((A ^ b) v) (by
        rw [← neg_one_smul ℂ A, smul_pow, LinearMap.smul_apply, ← Module.End.mul_apply, ← pow_add,
          hpow_ge (Nat.le_add_right N b), smul_zero]), Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← neg_one_smul ℂ A, smul_pow, LinearMap.smul_apply, ← Module.End.mul_apply, ← pow_add,
        smul_smul, smul_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm]
    have htot : ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N,
        ((-1 : ℂ) ^ a * (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) • (A ^ (a + b)) v =
        ∑ s ∈ Finset.range N,
          (∑ p ∈ Finset.antidiagonal s,
            (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) •
            (A ^ s) v := by
      rw [← Finset.sum_product']
      let sub := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N)
      rw [Finset.sum_product_right, ← Finset.sum_product']
      have hsub : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) • (A ^ (p.1 + p.2)) v =
          ∑ p ∈ sub, ((-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) •
            (A ^ (p.1 + p.2)) v :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hns => by
          have hge : N ≤ p.1 + p.2 := not_lt.mp fun hlt => hns (Finset.mem_filter.mpr ⟨hp, hlt⟩)
          rw [hpow_ge hge, smul_zero]).symm
      rw [hsub, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (t := Finset.range N) (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_smul]
      have hfib : sub.filter (fun p : ℕ × ℕ => p.1 + p.2 = s) = Finset.antidiagonal s := by
        ext ⟨a, b⟩
        have hsN : s < N := Finset.mem_range.mp hs
        simp only [sub, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal]
        omega
      rw [hfib]
      exact Finset.sum_congr rfl fun p hp => by rw [Finset.mem_antidiagonal.mp hp]
    rw [htot]
    by_cases hN0 : N = 0
    · subst hN0; simp at hN; simp [hN]
    · have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0term : (∑ p ∈ Finset.antidiagonal 0,
          (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) • (A ^ 0) v = v := by
        simp
      have hrest : ∑ s ∈ (Finset.range N).erase 0,
          (∑ p ∈ Finset.antidiagonal s,
            (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) • (A ^ s) v = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have hbinom : ∑ p ∈ Finset.antidiagonal s,
            (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ = 0 := by
          have h0 : ((-1 : ℂ) + 1) ^ s = 0 := by rw [neg_add_cancel, zero_pow hs_ne]
          rw [Commute.add_pow (Commute.all (-1 : ℂ) 1)] at h0
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsf : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
          have hmul : (s.factorial : ℂ) * (∑ k ∈ Finset.range (s + 1),
              (-1 : ℂ) ^ k * (k.factorial : ℂ)⁻¹ * ((s - k).factorial : ℂ)⁻¹) =
              ∑ k ∈ Finset.range (s + 1), (-1 : ℂ) ^ k * 1 ^ (s - k) * (s.choose k : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hch : (s.choose k : ℂ) * (k.factorial : ℂ) * ((s - k).factorial : ℂ) =
                (s.factorial : ℂ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hks
            have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hskf : ((s - k).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - k))
            rw [one_pow, mul_one, ← hch]
            field_simp [hkf, hskf]
          have : (s.factorial : ℂ) * (∑ k ∈ Finset.range (s + 1),
              (-1 : ℂ) ^ k * (k.factorial : ℂ)⁻¹ * ((s - k).factorial : ℂ)⁻¹) = 0 := by
            rw [hmul]
            simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h0
          exact (mul_eq_zero.mp this).resolve_left hsf
        rw [hbinom, zero_smul]
      rw [h0term, hrest, add_zero]
  exact Function.LeftInverse.injective hleft

/-- Adjoint-nilpotency of order `≤ 3` gives the exact Baker-Campbell-Hausdorff conjugation
`exp(A) (T v) = (T + [A, T] + (1/2) [A, [A, T]]) (exp(A) v)`. -/
lemma lnilExp_conj_ad3 {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A T : Module.End ℂ V) (hA : ∀ v : V, ∃ N : ℕ, (A ^ N) v = 0)
    (T₁ T₂ : Module.End ℂ V)
    (h1 : A * T - T * A = T₁) (h2 : A * T₁ - T₁ * A = T₂) (h3 : A * T₂ - T₂ * A = 0)
    (v : V) :
    lnilExp A hA (T v) =
      (T + T₁ + (2 : ℂ)⁻¹ • T₂) (lnilExp A hA v) := by
  have hAT : A * T = T * A + T₁ := sub_eq_iff_eq_add'.mp h1
  have hAT₁ : A * T₁ = T₁ * A + T₂ := sub_eq_iff_eq_add'.mp h2
  have hAT₂ : A * T₂ = T₂ * A := sub_eq_zero.mp h3
  have hpow2 : ∀ n : ℕ, A ^ n * T₂ = T₂ * A ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hAT₂, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have hpow1 : ∀ n : ℕ, A ^ (n + 1) * T₁ = T₁ * A ^ (n + 1) + ((n + 1 : ℕ) : ℂ) • (T₂ * A ^ n) := by
    intro n; induction n with
    | zero => simp [hAT₁]
    | succ n ih =>
      rw [pow_succ' A (n + 1), mul_assoc, ih, mul_add, ← mul_assoc, hAT₁, add_mul,
        mul_smul_comm, ← mul_assoc A T₂, hAT₂, mul_assoc T₁, ← pow_succ' A (n + 1),
        mul_assoc T₂, ← pow_succ' A n, add_assoc]
      congr 1
      have h1s : T₂ * A ^ (n + 1) + ((n + 1 : ℕ) : ℂ) • (T₂ * A ^ (n + 1)) =
          ((1 : ℂ) + ((n + 1 : ℕ) : ℂ)) • (T₂ * A ^ (n + 1)) := by
        rw [add_smul, one_smul]
      rw [h1s]; congr 1; push_cast; ring
  have hpow0 : ∀ n : ℕ,
      ((n.factorial : ℂ)⁻¹) • (A ^ n * T) =
        ((n.factorial : ℂ)⁻¹) • (T * A ^ n) +
        (if 1 ≤ n then (((n - 1).factorial : ℂ)⁻¹) • (T₁ * A ^ (n - 1)) else 0) +
        (if 2 ≤ n then ((2 : ℂ)⁻¹ * ((n - 2).factorial : ℂ)⁻¹) • (T₂ * A ^ (n - 2)) else 0) := by
    have hraw : ∀ n : ℕ, A ^ n * T =
        T * A ^ n +
        (if 1 ≤ n then (n : ℂ) • (T₁ * A ^ (n - 1)) else 0) +
        (if 2 ≤ n then (((n : ℂ) * ((n : ℂ) - 1)) / 2) • (T₂ * A ^ (n - 2)) else 0) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp [hAT]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          have h1m : 1 ≤ m + 1 := by omega
          have h1m' : 1 ≤ m + 2 := by omega
          have h2m' : 2 ≤ m + 2 := by omega
          rw [pow_succ' A (m + 1), mul_assoc, ih]
          simp only [if_pos h1m, if_pos h1m', if_pos h2m', Nat.add_sub_cancel]
          have hms1 : m.succ = m + 1 := rfl
          simp only [hms1, Nat.add_sub_cancel]
          rw [mul_add, mul_add, ← mul_assoc, hAT, add_mul, mul_assoc T, ← pow_succ' A (m + 1),
            mul_smul_comm, ← mul_assoc A T₁, hAT₁, add_mul, mul_assoc T₁, ← pow_succ' A m,
            smul_add]
          by_cases hm0 : m = 0
          · subst hm0
            simp only [show ¬ (2 ≤ 1) by omega, if_false, mul_zero, add_zero, zero_add,
              Nat.cast_one, one_smul, pow_zero, mul_one, show (1 + 1 : ℕ) = 2 by rfl,
              Nat.cast_ofNat]
            have hc : (2 : ℂ) * (2 - 1) / 2 = 1 := by norm_num
            rw [hc, one_smul, ← add_assoc, add_assoc (T * A ^ 2), ← two_smul ℂ (T₁ * A ^ 1)]
            norm_num
          · have h2m : 2 ≤ m + 1 := by omega
            have hsub : m + 1 - 2 = m - 1 := by omega
            have hpowm : A * A ^ (m - 1) = A ^ m := by
              rw [← pow_succ']; congr 1; omega
            simp only [if_pos h2m, hsub, mul_smul_comm, ← mul_assoc A T₂, hAT₂,
              mul_assoc T₂, hpowm]
            have h1s : T₁ * A ^ (m + 1) + ((m + 1 : ℕ) : ℂ) • (T₁ * A ^ (m + 1)) =
                ((m + 1 + 1 : ℕ) : ℂ) • (T₁ * A ^ (m + 1)) := by
              have : T₁ * A ^ (m + 1) + ((m + 1 : ℕ) : ℂ) • (T₁ * A ^ (m + 1)) =
                  ((1 : ℂ) + ((m + 1 : ℕ) : ℂ)) • (T₁ * A ^ (m + 1)) := by
                rw [add_smul, one_smul]
              rw [this]; congr 1; push_cast; ring
            have h2s : ((m + 1 : ℕ) : ℂ) • (T₂ * A ^ m) +
                (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - 1) / 2) • (T₂ * A ^ m) =
                (((m + 1 + 1 : ℕ) : ℂ) * (((m + 1 + 1 : ℕ) : ℂ) - 1) / 2) • (T₂ * A ^ m) := by
              rw [← add_smul]; congr 1; push_cast; ring
            have hsub2 : m + 1 + 1 - 2 = m := rfl
            rw [hsub2, add_assoc (T * A ^ (m + 2)), ← add_assoc (T₁ * A ^ (m + 1)), h1s,
              add_assoc (T * A ^ (m + 2)), add_assoc (((m + 1 + 1 : ℕ) : ℂ) • (T₁ * A ^ (m + 1))),
              h2s, ← add_assoc]
    intro n
    rw [hraw n, smul_add, smul_add]
    congr 1
    · congr 1
      split_ifs with h1n
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        have hms : m.succ - 1 = m := rfl
        rw [hms, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        congr 1; field_simp [hm1]
      · simp
    · split_ifs with h2n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [Nat.add_sub_cancel, smul_smul, Nat.factorial_succ, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_mul]
        have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hsub : ((m + 2 : ℕ) : ℂ) - 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hsub]
        congr 1; field_simp [hm2, hm1, hmf]
      · simp
  rcases hA v with ⟨N, hNv⟩
  have hpow_ge : ∀ {n : ℕ}, N ≤ n → (A ^ n) v = 0 := fun {n} hle => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, pow_add, Module.End.mul_apply, hNv, map_zero]
  have hNTv : (A ^ (N + 2)) (T v) = 0 := by
    have hfac : (((N + 2).factorial : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h0 := LinearMap.congr_fun (hpow0 (N + 2)) v
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      show 1 ≤ N + 2 by omega, show 2 ≤ N + 2 by omega, if_true,
      show N + 2 - 1 = N + 1 by omega, Nat.add_sub_cancel,
      hpow_ge (Nat.le_add_right N 2), hpow_ge (Nat.le_succ N), hNv,
      map_zero, smul_zero, add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_left hfac
  rw [lnilExp_eq_range A hA (T v) hNTv]
  have hsum : ∑ n ∈ Finset.range (N + 2), ((n.factorial : ℂ)⁻¹) • (A ^ n) (T v) =
      (∑ n ∈ Finset.range (N + 2), T (((n.factorial : ℂ)⁻¹) • (A ^ n) v)) +
      (∑ n ∈ Finset.range (N + 2),
        if 1 ≤ n then T₁ ((((n - 1).factorial : ℂ)⁻¹) • (A ^ (n - 1)) v) else 0) +
      (∑ n ∈ Finset.range (N + 2),
        if 2 ≤ n then (2 : ℂ)⁻¹ • T₂ ((((n - 2).factorial : ℂ)⁻¹) • (A ^ (n - 2)) v) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h0 := LinearMap.congr_fun (hpow0 n) v
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply] at h0
    rw [h0]
    congr 1
    · congr 1
      · rw [map_smul]
      · split_ifs <;> simp [map_smul]
    · split_ifs
      · simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      · rfl
  rw [hsum]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  congr 1
  · congr 1
    · rw [lnilExp_eq_range A hA v (hpow_ge (Nat.le_add_right N 2)), map_sum]
    · rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
      simp only [show ∀ k : ℕ, 1 ≤ k + 1 from fun _ => by omega, if_true, Nat.add_sub_cancel]
      rw [lnilExp_eq_range A hA v (hpow_ge (Nat.le_succ N)), map_sum]
  · rw [Finset.sum_range_succ', if_neg (by omega), add_zero,
      Finset.sum_range_succ', if_neg (by omega), add_zero]
    simp only [show ∀ k : ℕ, 2 ≤ k + 1 + 1 from fun _ => by omega, if_true,
      show ∀ k : ℕ, k + 1 + 1 - 2 = k from fun _ => by omega]
    rw [← Finset.smul_sum, lnilExp_eq_range A hA v hNv, map_sum]

/-- Complete package for `SimpleHW μ` (`μ ∈ Λ⁺`): finite-dimensional, direct sum of weight spaces
with weights `≤ μ`, multiplicity `1` at `μ`, and `W`-invariant weight multiplicities. -/
lemma simpleHW_base (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu) :
    (∀ nu : Module.Dual ℂ h,
      FiniteDimensional ℂ (modWtSpace (g := g) (h := h)
        (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu)) ∧
    Module.finrank ℂ (modWtSpace (g := g) (h := h)
      (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) mu) = 1 ∧
    (∀ nu : Module.Dual ℂ h,
      modWtSpace (g := g) (h := h) (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu ≠ ⊥ →
        domLe B nu mu ∧ IsIntegralWt B nu) ∧
    (⨆ nu : Module.Dual ℂ h, modWtSpace (g := g) (h := h)
      (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu) = ⊤ := by
  classical
  let T := mkTriData B
  let V := Verma (g := g) (h := h) (Ψ := Ψ) mu
  let J := maxVermaSub (g := g) (h := h) (Ψ := Ψ) mu
  let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
  let bF : (Fin T.m →₀ ℕ) → V := fun I => Submodule.Quotient.mk (T.monF I)
  let bV : Module.Basis (Fin T.m →₀ ℕ) ℂ V :=
    Module.Basis.mk (T.verma_monF_linearIndependent hΨ mu) (T.verma_monF_span hΨ mu).ge
  have hbV : ∀ I, bV I = bF I := fun I => Module.Basis.mk_apply _ _ I
  let qL : V →ₗ[ℂ] L :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hqL_smul : ∀ (u : EnvAlg g) (z : V), qL (u • z) = u • qL z := fun _ _ => rfl
  have hqL_wt : ∀ {nu : Module.Dual ℂ h} {z : V},
      z ∈ modWtSpace (g := g) (h := h) V nu → qL z ∈ modWtSpace (g := g) (h := h) L nu :=
    fun hz x => by rw [← hqL_smul, hz x, map_smul]
  have hJ_not_v : bF 0 ∉ J := by
    have hproper_not : ∀ N : Submodule (EnvAlg g) V, N ≠ ⊤ → bF 0 ∉ N := by
      intro N hN hmem
      apply hN
      rw [eq_top_iff]
      intro z _
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have h0 : bF 0 = Submodule.Quotient.mk 1 := by simp [bF, T.monF_zero]
      have huz : (Submodule.Quotient.mk u : V) = u • bF 0 := by
        rw [h0]; change Submodule.Quotient.mk u = Submodule.Quotient.mk (u * 1); rw [mul_one]
      rw [huz]; exact N.smul_mem u hmem
    have hproper_repr : ∀ N : Submodule (EnvAlg g) V, N ≠ ⊤ →
        ∀ z ∈ N, bV.repr z 0 = 0 := by
      intro N hN z hz
      have hsum := bV.linearCombination_repr z
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
      let sWt : Finset (Module.Dual ℂ h) := (bV.repr z).support.image (T.vermaWt mu)
      let part : Module.Dual ℂ h → V := fun nu =>
        ∑ I ∈ (bV.repr z).support.filter (fun I => T.vermaWt mu I = nu),
          bV.repr z I • bV I
      have hpart_sum : ∑ nu ∈ sWt, part nu = z := by
        rw [← hsum]
        exact Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem _ hI) _
      have hpart_wt : ∀ nu ∈ sWt, part nu ∈ modWtSpace (g := g) (h := h) V nu := fun nu _ =>
        Submodule.sum_mem _ fun I hI => by
          rw [hbV, ← (Finset.mem_filter.mp hI).2]
          exact Submodule.smul_mem _ _ (T.monF_mem_modWtSpace mu I)
      by_contra hc0
      have h0mem : (0 : Fin T.m →₀ ℕ) ∈ (bV.repr z).support := Finsupp.mem_support_iff.mpr hc0
      have hmu_mem : mu ∈ sWt := by
        have : T.vermaWt mu 0 = mu := (T.vermaWt_domLe mu 0).2.mpr rfl
        rw [← this]; exact Finset.mem_image_of_mem _ h0mem
      have hpart_mu_in : part mu ∈ N :=
        mem_of_sum_modWtSpace (g := g) (h := h) N sWt part hpart_wt (hpart_sum ▸ hz) mu hmu_mem
      have hfilt0 : (bV.repr z).support.filter (fun I => T.vermaWt mu I = mu) = {0} := by
        ext I
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, (T.vermaWt_domLe mu I).2,
          Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hc0, h⟩⟩
      have hpm : part mu = bV.repr z 0 • bF 0 := by
        simp only [part, hfilt0, Finset.sum_singleton, hbV]
      rw [hpm] at hpart_mu_in
      have hsc := N.smul_mem (algebraMap ℂ (EnvAlg g) (bV.repr z 0)⁻¹) hpart_mu_in
      rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsc
      exact hproper_not N hN hsc
    let K0 : Submodule ℂ V := LinearMap.ker ((Finsupp.lapply (0 : Fin T.m →₀ ℕ)).comp bV.repr.toLinearMap)
    have hJle : ∀ z ∈ J, z ∈ K0 := by
      have hJsup : J = ⨆ N : {N : Submodule (EnvAlg g) V // N ≠ ⊤}, N.1 := by
        change sSup {N : Submodule (EnvAlg g) V | N ≠ ⊤} = _
        ext w; simp [Submodule.mem_sSup, Submodule.mem_iSup]
      intro z hz
      rw [hJsup] at hz
      exact Submodule.iSup_induction (fun N : {N : Submodule (EnvAlg g) V // N ≠ ⊤} => N.1)
        (motive := fun w => w ∈ K0) hz
        (fun N w hwN => show bV.repr w 0 = 0 from hproper_repr N.1 N.2 w hwN)
        K0.zero_mem (fun _ _ h1 h2 => K0.add_mem h1 h2)
    intro h0in
    have h1 : bV.repr (bF 0) 0 = 0 := hJle (bF 0) h0in
    rw [← hbV, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  let vL : L := qL (bF 0)
  have hvL_ne : vL ≠ 0 := fun h0 => hJ_not_v ((Submodule.Quotient.mk_eq_zero J).mp h0)
  have hvL_eq : bF 0 = vermaGen (g := g) (h := h) (Ψ := Ψ) mu := by
    simp [bF, vermaGen, T.monF_zero]
  -- Decomposition of any `x ∈ L` into weight vectors `qL (bF I)`
  let wtSpanL : Module.Dual ℂ h → Submodule ℂ L := fun nu =>
    Submodule.span ℂ {z : L | ∃ I : Fin T.m →₀ ℕ, T.vermaWt mu I = nu ∧ z = qL (bF I)}
  have hwtSpan_le : ∀ nu, wtSpanL nu ≤ modWtSpace (g := g) (h := h) L nu := by
    intro nu; rw [Submodule.span_le]
    rintro _ ⟨I, rfl, rfl⟩
    exact hqL_wt (T.monF_mem_modWtSpace mu I)
  have hwtSpan_top : (⨆ nu, wtSpanL nu) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J y
    change qL z ∈ _
    rw [← bV.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun I _ => ?_
    rw [map_smul, hbV]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (T.vermaWt mu I)
        (Submodule.subset_span ⟨I, rfl, rfl⟩))
  have hwtSpace_eq : ∀ nu, modWtSpace (g := g) (h := h) L nu = wtSpanL nu := by
    intro nu
    refine le_antisymm ?_ (hwtSpan_le nu)
    intro y hy
    have hmem : y ∈ ⨆ nu', wtSpanL nu' := hwtSpan_top.symm ▸ Submodule.mem_top
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem with ⟨f, hf, hf_sum⟩
    have hdiff : y - f nu ∈ modWtSpace (g := g) (h := h) L nu :=
      Submodule.sub_mem _ hy (hwtSpan_le nu (hf nu))
    have hother : y - f nu ∈ ⨆ (nu' : Module.Dual ℂ h) (_ : nu' ≠ nu),
        modWtSpace (g := g) (h := h) L nu' := by
      have heq : y - f nu = ∑ nu' ∈ f.support.erase nu, f nu' := by
        rw [← hf_sum, Finsupp.sum]
        by_cases hnm : nu ∈ f.support
        · rw [← Finset.add_sum_erase _ _ hnm, add_sub_cancel_left]
        · rw [Finsupp.notMem_support_iff.mp hnm, sub_zero, Finset.erase_eq_of_notMem hnm]
      rw [heq]
      exact Submodule.sum_mem _ fun nu' hnu' =>
        Submodule.mem_iSup_of_mem nu' (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hnu').1 (hwtSpan_le nu' (hf nu')))
    have h0 : y - f nu = 0 :=
      Submodule.disjoint_def.mp ((modWtSpace_iSupIndep (g := g) (h := h) L) nu) _ hdiff hother
    rw [sub_eq_zero.mp h0]; exact hf nu
  have hwt_fd : ∀ nu, FiniteDimensional ℂ (modWtSpace (g := g) (h := h) L nu) := by
    intro nu
    rw [hwtSpace_eq nu]
    have hfin : {z : L | ∃ I : Fin T.m →₀ ℕ, T.vermaWt mu I = nu ∧ z = qL (bF I)}.Finite :=
      ((T.vermaWt_fiber_finite mu nu).image (fun I => qL (bF I))).subset fun _ ⟨I, hI, hz⟩ =>
        ⟨I, hI, hz.symm⟩
    exact Module.Finite.span_of_finite ℂ hfin
  have hwt_mu_dim : Module.finrank ℂ (modWtSpace (g := g) (h := h) L mu) = 1 := by
    have hsp : modWtSpace (g := g) (h := h) L mu = Submodule.span ℂ ({vL} : Set L) := by
      rw [hwtSpace_eq mu]
      have hset : {z : L | ∃ I : Fin T.m →₀ ℕ, T.vermaWt mu I = mu ∧ z = qL (bF I)} =
          ({vL} : Set L) := by
        ext z; constructor
        · rintro ⟨I, hI, rfl⟩; rw [(T.vermaWt_domLe mu I).2.mp hI]; rfl
        · rintro rfl; exact ⟨0, (T.vermaWt_domLe mu 0).2.mpr rfl, rfl⟩
      change Submodule.span ℂ _ = _; rw [hset]
    rw [hsp, finrank_span_singleton hvL_ne]
  have hwt_dom : ∀ nu, modWtSpace (g := g) (h := h) L nu ≠ ⊥ →
      domLe B nu mu ∧ IsIntegralWt B nu := by
    intro nu hne
    rw [hwtSpace_eq nu] at hne
    have hex : ∃ I : Fin T.m →₀ ℕ, T.vermaWt mu I = nu := by
      by_contra! hall
      apply hne
      have : {z : L | ∃ I : Fin T.m →₀ ℕ, T.vermaWt mu I = nu ∧ z = qL (bF I)} = ∅ := by
        ext z; simp [hall]
      simp [wtSpanL, this]
    rcases hex with ⟨I, rfl⟩
    refine ⟨(T.vermaWt_domLe mu I).1, ?_⟩
    rcases (T.vermaWt_domLe mu I).1 with ⟨c, hc⟩
    have hsub : T.vermaWt mu I = mu - ∑ j : B.support, (c j : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
      rw [← hc]; abel
    rw [hsub]
    refine isIntegralWt_sub B (isIntegralWt_of_dom B hΨ hmu) fun i => ?_
    choose zf hzf using fun j : B.support => isIntegralWt_root B j.1 i
    refine ⟨∑ j : B.support, (c j : ℤ) * zf j, ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun j _ => by rw [← hzf j]
  have hwt_top : (⨆ nu : Module.Dual ℂ h, modWtSpace (g := g) (h := h) L nu) = ⊤ := by
    rw [← hwtSpan_top]; exact iSup_congr fun nu => hwtSpace_eq nu
  exact ⟨hwt_fd, hwt_mu_dim, hwt_dom, hwt_top⟩

/-- In `SimpleHW μ` (`μ ∈ Λ⁺`), each simple negative root vector of an `sl_2`-triple kills the
highest-weight vector after `μ(α_j^∨) + 1` steps. -/
lemma simpleHW_fj_pow_zero (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h)
    (j : B.support) (mj : ℕ) (hmj : mu (IsKilling.coroot j.1.1) = (mj : ℂ))
    {hj ej fj : g}
    (ht : IsSl2Triple hj ej fj)
    (hej : ej ∈ genWeightSpace g (j.1.1 : h → ℂ))
    (hfj : fj ∈ genWeightSpace g (-(j.1.1 : h → ℂ))) :
    (UniversalEnvelopingAlgebra.ι ℂ fj ^ (mj + 1)) •
      (Submodule.Quotient.mk (vermaGen (g := g) (h := h) (Ψ := Ψ) mu) :
        SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) = 0 := by
  classical
  let T : TriData g h B := mkTriData B
  let V := Verma (g := g) (h := h) (Ψ := Ψ) mu
  let J := maxVermaSub (g := g) (h := h) (Ψ := Ψ) mu
  let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
  let wv : V := (UniversalEnvelopingAlgebra.ι ℂ fj ^ (mj + 1)) •
    vermaGen (g := g) (h := h) (Ψ := Ψ) mu
  rcases sl2_verma_singular B hΨ mu (vermaGen (g := g) (h := h) (Ψ := Ψ) mu)
    (verma_cartan_act (g := g) (h := h) (Ψ := Ψ) mu)
    (fun _ hy => verma_pos_act (g := g) (h := h) (Ψ := Ψ) mu hy)
    j mj hmj ht hej hfj with ⟨hw_cart, hw_pos⟩
  let mu' : Module.Dual ℂ h := mu - ((mj + 1 : ℕ) : ℂ) • (j.1.1 : Module.Dual ℂ h)
  have hwv_wt : wv ∈ modWtSpace (g := g) (h := h) V mu' := hw_cart
  let subW : Submodule ℂ V :=
    ⨆ (nu : Module.Dual ℂ h) (_ : nu ≠ mu), modWtSpace (g := g) (h := h) V nu
  have hstep_wt : ∀ I : Fin T.m →₀ ℕ, T.monF I • wv ∈ subW := by
    intro I
    have hIwt : T.monF I • wv ∈ modWtSpace (g := g) (h := h) V (T.vermaWt mu' I) := by
      intro x
      let M := T.joinIdx I 0 0
      have hM : T.monF I = pbwMon T.triBasis M := by
        rw [T.pbwMon_factor M, T.partF_join, T.partH_join, T.partE_join, pbwMon_zero,
          map_one, T.monE_zero, mul_one, mul_one]
      have hcomm := ad_cartan_pbwMon T x M
      rw [T.partF_join, T.partE_join, ← hM] at hcomm
      have hmul : UniversalEnvelopingAlgebra.ι ℂ (x : g) * T.monF I =
          T.monF I * UniversalEnvelopingAlgebra.ι ℂ (x : g) +
            (∑ p : Fin T.m, -((I p : ℂ) * (T.posRoot p).1.1 x)) • T.monF I := by
        rw [← sub_eq_iff_eq_add', hcomm]; congr 1; simp
      rw [← mul_smul, hmul, add_smul, mul_smul, hwv_wt x, ← algebraMap_smul (EnvAlg g) (mu' x),
        ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul, smul_assoc, ← add_smul]
      congr 1; simp [TriData.vermaWt, sub_eq_add_neg]
    have hne_mu : T.vermaWt mu' I ≠ mu := by
      intro heq
      have hle_strict : domLe B mu' mu :=
        ⟨fun i => if i = j then mj + 1 else 0, by simp [mu']⟩
      have hle1 : domLe B mu mu' := by rw [← heq]; exact (T.vermaWt_domLe mu' I).1
      have heqm := domLe_antisymm B hle1 hle_strict
      have h0 : ((mj + 1 : ℕ) : ℂ) • (j.1.1 : Module.Dual ℂ h) = 0 := by
        have : mu - mu' = 0 := sub_eq_zero.mpr heqm
        simpa [mu'] using this
      have hne_c : ((mj + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero mj
      exact (IsKilling.rootSystem h).ne_zero j.1 ((smul_eq_zero.mp h0).resolve_left hne_c)
    exact Submodule.mem_iSup_of_mem (T.vermaWt mu' I) (Submodule.mem_iSup_of_mem hne_mu hIwt)
  have hcart_w : ∀ p : UniversalEnvelopingAlgebra ℂ h,
      cartanToEnv g h p • wv = evalWeight g h mu' p • wv := by
    let subA : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ h) :=
      { carrier := {p | cartanToEnv g h p • wv = evalWeight g h mu' p • wv}
        mul_mem' := fun {p₁ p₂} h₁ h₂ => by
          change cartanToEnv g h (p₁ * p₂) • wv = evalWeight g h mu' (p₁ * p₂) • wv
          rw [map_mul, mul_smul, h₂, ← algebraMap_smul (EnvAlg g), ← mul_smul,
            ← Algebra.commutes, mul_smul, algebraMap_smul, h₁, smul_smul, map_mul, mul_comm]
        one_mem' := by change cartanToEnv g h 1 • wv = evalWeight g h mu' 1 • wv; simp
        add_mem' := fun {p₁ p₂} h₁ h₂ => by
          change cartanToEnv g h (p₁ + p₂) • wv = evalWeight g h mu' (p₁ + p₂) • wv
          rw [map_add, map_add, add_smul, add_smul, h₁, h₂]
        algebraMap_mem' := fun c => by
          change cartanToEnv g h (algebraMap ℂ _ c) • wv =
            evalWeight g h mu' (algebraMap ℂ _ c) • wv
          simp [AlgHom.commutes, algebraMap_smul] }
    have htopA : subA = ⊤ := eq_top_iff.mpr (by
      rw [← pbw_ad_gen (L := h), Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      change cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ x) • wv =
        evalWeight g h mu' (UniversalEnvelopingAlgebra.ι ℂ x) • wv
      have h1 : cartanToEnv g h (UniversalEnvelopingAlgebra.ι ℂ x) =
          UniversalEnvelopingAlgebra.ι ℂ (x : g) := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      have h2 : evalWeight g h mu' (UniversalEnvelopingAlgebra.ι ℂ x) = mu' x := by
        change (UniversalEnvelopingAlgebra.lift ℂ _) _ = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [h1, h2]; exact hw_cart x)
    intro p
    have hp : p ∈ (⊤ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ h)) := Algebra.mem_top
    rw [← htopA] at hp; exact hp
  let Nw : Submodule (EnvAlg g) V := Submodule.span (EnvAlg g) ({wv} : Set V)
  have hNw_le : ∀ z ∈ Nw, z ∈ subW := by
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨u, rfl⟩
    rw [← (pbwBasis T.triBasis).linearCombination_repr u, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_smul]
    refine subW.sum_mem fun M _ => ?_
    rw [smul_assoc, pbwBasis_apply, T.pbwMon_factor M, mul_smul]
    refine subW.smul_mem _ ?_
    by_cases hE0 : T.partE M = 0
    · rw [hE0, T.monE_zero, one_smul, mul_smul, hcart_w, ← algebraMap_smul (EnvAlg g),
        ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]
      exact subW.smul_mem _ (hstep_wt (T.partF M))
    · have hSne : (T.partE M).support.Nonempty := Finsupp.support_nonempty_iff.mpr hE0
      let p₀ := (T.partE M).support.max' hSne
      have hp₀ : T.partE M p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hSne)
      have hmax : ∀ p : Fin T.m, p₀ < p → T.partE M p = 0 := fun p hp =>
        by_contra fun h1 =>
          not_lt_of_ge (Finset.le_max' _ p (Finsupp.mem_support_iff.mpr h1)) hp
      have haux : ∀ l : List (Fin T.m), l.Pairwise (· < ·) → p₀ ∈ l →
          (∀ p ∈ l, p₀ < p → T.partE M p = 0) →
          ∃ u', (l.map (fun p => UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod =
            u' * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := by
        intro l hpw hmem hz
        induction l with
        | nil => cases hmem
        | cons a l ih =>
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have ht1 : (l.map (fun p =>
                UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p)).prod = 1 := by
              have h1 : l.map (fun p =>
                  UniversalEnvelopingAlgebra.ι ℂ (T.E p) ^ T.partE M p) =
                  l.map (fun _ => (1 : EnvAlg g)) :=
                List.map_congr_left fun p hp => by
                  simp [hz p (List.mem_cons_of_mem p₀ hp) (hpw.1 p hp)]
              rw [h1]; simp
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
            exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) ^ k,
              by rw [List.map_cons, List.prod_cons, ht1, mul_one, hk, pow_succ]⟩
          · rcases ih hpw.2 hmem' (fun p hp hlt => hz p (List.mem_cons_of_mem a hp) hlt)
              with ⟨u', hu'⟩
            exact ⟨UniversalEnvelopingAlgebra.ι ℂ (T.E a) ^ T.partE M a * u',
              by rw [List.map_cons, List.prod_cons, hu', mul_assoc]⟩
      rcases haux (List.finRange T.m) (List.pairwise_lt_finRange T.m) (List.mem_finRange p₀)
        (fun p _ hlt => hmax p hlt) with ⟨u', hu'⟩
      have hp₀_mem : T.E p₀ ∈ posRootSubspace g h Ψ := by
        rw [T.posRootSubspace_eq_span hΨ]; exact Submodule.subset_span ⟨p₀, rfl⟩
      have hme : T.monE (T.partE M) = u' * UniversalEnvelopingAlgebra.ι ℂ (T.E p₀) := hu'
      have hEw : T.monE (T.partE M) • wv = 0 := by
        rw [hme, mul_smul]; exact (congrArg (u' • ·) (hw_pos (T.E p₀) hp₀_mem)).trans (smul_zero u')
      rw [hEw, smul_zero]
      exact subW.zero_mem
  have hNw_ne : Nw ≠ ⊤ := by
    intro htop
    have hv0_mem : (Submodule.Quotient.mk (T.monF 0) : V) ∈ Nw := htop.symm ▸ Submodule.mem_top
    have hv_sub : (Submodule.Quotient.mk (T.monF 0) : V) ∈ subW := hNw_le _ hv0_mem
    have hv_mu : (Submodule.Quotient.mk (T.monF 0) : V) ∈
        modWtSpace (g := g) (h := h) V mu := by
      have := T.monF_mem_modWtSpace (Ψ := Ψ) mu 0
      rwa [(T.vermaWt_domLe mu 0).2.mpr rfl] at this
    have h0 : (Submodule.Quotient.mk (T.monF 0) : V) = 0 := Submodule.disjoint_def.mp
      ((modWtSpace_iSupIndep (g := g) (h := h) V) mu) _ hv_mu hv_sub
    exact (T.verma_monF_linearIndependent hΨ mu).ne_zero 0 h0
  have hwv_J : wv ∈ J := (le_sSup hNw_ne : Nw ≤ J) (Submodule.subset_span (Set.mem_singleton wv))
  change (Submodule.Quotient.mk wv : L) = 0
  exact (Submodule.Quotient.mk_eq_zero J).mpr hwv_J

/-- Complete package for `SimpleHW μ` (`μ ∈ Λ⁺`): finite-dimensional, direct sum of weight spaces
with `dim L(μ)_μ = 1`, all weights integral and `≤ μ`, and Weyl-invariant weight multiplicities. -/
lemma root_ad_nilpotent {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (j : B.support) {fj : g} (hfj : fj ∈ genWeightSpace g (-(j.1.1 : h → ℂ))) (x : g) :
    ∃ M : ℕ, (LieAlgebra.ad ℂ g fj ^ M) x = 0 := by
  classical
  have hwt_nil : ∀ (χ : h → ℂ) (y : g), y ∈ genWeightSpace g χ →
      ∃ M : ℕ, (LieAlgebra.ad ℂ g fj ^ M) y = 0 := by
    intro χ y hy
    have hpow_mem : ∀ n : ℕ, (LieAlgebra.ad ℂ g fj ^ n) y ∈
        genWeightSpace g (χ - n • (j.1.1 : h → ℂ)) := by
      intro n; induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
        have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hfj ih
        have hwt : -(j.1.1 : h → ℂ) + (χ - n • (j.1.1 : h → ℂ)) =
            χ - (n + 1) • (j.1.1 : h → ℂ) := by ext t; simp; ring
        rwa [hwt] at hm
    by_contra! hall
    have hinj : Function.Injective (fun n : ℕ => χ - n • (j.1.1 : h → ℂ)) := by
      intro a b hab
      have hsub : ((a : ℂ) - (b : ℂ)) • (j.1.1 : h → ℂ) = 0 := by
        ext t; have := congrFun hab t
        simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination -this
      have h0 : (a : ℂ) - (b : ℂ) = 0 :=
        (smul_eq_zero.mp hsub).resolve_right (LieSubalgebra.isNonZero_coe_root j.1)
      exact Nat.cast_injective (sub_eq_zero.mp h0)
    have hfin_ne : {ψ : h → ℂ | genWeightSpace g ψ ≠ ⊥}.Finite := by
      let f' : Weight ℂ h g → (h → ℂ) := fun w => (w : h → ℂ)
      exact (Set.finite_range f').subset fun ψ hψ => ⟨⟨ψ, hψ⟩, rfl⟩
    have hsub : Set.range (fun n : ℕ => χ - n • (j.1.1 : h → ℂ)) ⊆
        {ψ : h → ℂ | genWeightSpace g ψ ≠ ⊥} := by
      rintro _ ⟨n, rfl⟩ hb
      exact hall n ((LieSubmodule.mem_bot _).mp (hb ▸ hpow_mem n))
    exact (Set.infinite_range_of_injective hinj) (hfin_ne.subset hsub)
  choose Mf hMf using fun idx : Fin (T.m + T.r + T.m) =>
    hwt_nil (T.triWt idx) (T.triBasis idx) (by rw [T.triBasis_apply]; exact T.triVec_mem_wt idx)
  refine ⟨Finset.univ.sup Mf, ?_⟩
  conv_lhs => rw [← T.triBasis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [map_smul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := Mf) (Finset.mem_univ idx))
  have hz : (LieAlgebra.ad ℂ g fj ^ Finset.univ.sup Mf) (T.triBasis idx) = 0 := by
    rw [hk, add_comm (Mf idx), pow_add, Module.End.mul_apply, hMf idx, map_zero]
  rw [hz, smul_zero]

/-- Pure `sl_2` Weyl-reflection conjugation for `θ = exp(E) exp(-F) exp(E)`. -/
private lemma sl2_theta_conj {L : Type u} [AddCommGroup L] [Module ℂ L]
    (E F H X : Module.End ℂ L) (c : ℂ)
    (hE : ∀ z : L, ∃ N : ℕ, (E ^ N) z = 0)
    (hF : ∀ z : L, ∃ N : ℕ, ((-F) ^ N) z = 0)
    (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = -((2 : ℂ) • F))
    (hXE : X * E - E * X = c • E)
    (hXF : X * F - F * X = (-c) • F) (z : L) :
    let expE := lnilExp E hE
    let expF := lnilExp (-F) hF
    let theta := expE.comp (expF.comp expE)
    X (theta z) = theta ((X - c • H) z) := by
  intro expE expF theta
  let X' : Module.End ℂ L := X - c • H
  have hcomm_s : ∀ (a : ℂ) (S : Module.End ℂ L), S * (a • S) - (a • S) * S = 0 :=
    fun a S => by rw [mul_smul_comm, smul_mul_assoc, sub_self]
  have hskew : ∀ A B : Module.End ℂ L, B * A - A * B = -(A * B - B * A) :=
    fun A B => by abel
  have hc1 : expE (X' z) = (X' + c • E) (expE z) := by
    have h1 : E * X' - X' * E = c • E := by
      show E * (X - c • H) - (X - c • H) * E = c • E
      have : E * (X - c • H) - (X - c • H) * E =
          -(X * E - E * X) + c • (H * E - E * H) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      rw [this, hXE, hHE, smul_smul, ← neg_one_smul ℂ (c • E), smul_smul, ← add_smul]
      congr 1; ring
    simpa using lnilExp_conj_ad3 E X' hE (c • E) 0 h1 (hcomm_s c E) (by simp) z
  have hc2a : expF (X' (expE z)) = (X' + c • F) (expF (expE z)) := by
    have h1 : (-F) * X' - X' * (-F) = c • F := by
      have : (-F) * (X - c • H) - (X - c • H) * (-F) =
          (X * F - F * X) - c • (H * F - F * H) := by
        simp only [neg_mul, mul_neg, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
          smul_neg]
        abel
      show (-F) * (X - c • H) - (X - c • H) * (-F) = c • F
      rw [this, hXF, hHF, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
      congr 1; ring
    have h2 : (-F) * (c • F) - (c • F) * (-F) = 0 := by
      simp only [neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, smul_neg, sub_self]
    simpa using lnilExp_conj_ad3 (-F) X' hF (c • F) 0 h1 h2 (by simp) (expE z)
  have hc2b : expF (E (expE z)) = (E + H - F) (expF (expE z)) := by
    have h1 : (-F) * E - E * (-F) = H := by
      have : (-F) * E - E * (-F) = E * F - F * E := by
        simp only [neg_mul, mul_neg]; abel
      rw [this, hEF]
    have h2 : (-F) * H - H * (-F) = -((2 : ℂ) • F) := by
      have : (-F) * H - H * (-F) = H * F - F * H := by
        simp only [neg_mul, mul_neg]; abel
      rw [this, hHF]
    have h3 : (-F) * (-((2 : ℂ) • F)) - (-((2 : ℂ) • F)) * (-F) = 0 := by
      simp only [neg_mul, mul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, smul_neg, sub_self]
    have hraw := lnilExp_conj_ad3 (-F) E hF H (-((2 : ℂ) • F)) h1 h2 h3 (expE z)
    have hsimp : E + H + (2 : ℂ)⁻¹ • (-((2 : ℂ) • F)) = E + H - F := by
      rw [smul_neg, smul_smul]; norm_num; abel
    rwa [hsimp] at hraw
  have hc2 : expF (expE (X' z)) = (X + c • E) (expF (expE z)) := by
    rw [hc1, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hc2a, hc2b]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_add, smul_sub]
    have hxh : X' (expF (expE z)) + c • H (expF (expE z)) = X (expF (expE z)) := by
      change (X - c • H + c • H) (expF (expE z)) = X (expF (expE z))
      rw [sub_add_cancel]
    rw [← hxh]; abel
  have hc3a : expE (X (expF (expE z))) = (X - c • E) (theta z) := by
    have h1 : E * X - X * E = (-c) • E := by rw [hskew X E, hXE, neg_smul]
    have hraw := lnilExp_conj_ad3 E X hE ((-c) • E) 0 h1 (hcomm_s (-c) E) (by simp)
      (expF (expE z))
    simpa [theta, neg_smul, sub_eq_add_neg] using hraw
  have hc3b : expE (E (expF (expE z))) = E (theta z) := by
    simpa [theta] using lnilExp_conj_ad3 E E hE 0 0 (sub_self (E * E)) (by simp) (by simp)
      (expF (expE z))
  symm
  change expE (expF (expE (X' z))) = X (theta z)
  rw [hc2, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hc3a, hc3b,
    LinearMap.sub_apply, LinearMap.smul_apply, sub_add_cancel]

private lemma simpleHW_weyl (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu)
    (w : weylGroup B) (nu : Module.Dual ℂ h) :
    Module.finrank ℂ (modWtSpace (g := g) (h := h)
      (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) (w.1 nu)) =
    Module.finrank ℂ (modWtSpace (g := g) (h := h)
      (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu) := by
  classical
  let T : TriData g h B := mkTriData B
  let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
  let vL : L := Submodule.Quotient.mk (vermaGen (g := g) (h := h) (Ψ := Ψ) mu)
  rcases simpleHW_base B hΨ mu hmu with ⟨hwt_fd, hwt_mu_dim, hwt_dom, hwt_top⟩
  let actEnd : g →ₗ[ℂ] Module.End ℂ L :=
    { toFun := fun x =>
        { toFun := fun z => UniversalEnvelopingAlgebra.ι ℂ x • z
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun c a => by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul (EnvAlg g) c, ← mul_smul, ← Algebra.commutes,
              mul_smul, algebraMap_smul] }
      map_add' := fun x y => LinearMap.ext fun z => by
        change UniversalEnvelopingAlgebra.ι ℂ (x + y) • z = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c x => LinearMap.ext fun z => by
        change UniversalEnvelopingAlgebra.ι ℂ (c • x) • z = _
        rw [map_smul, Algebra.smul_def, mul_smul, algebraMap_smul]; rfl }
  have hact_comm : ∀ x y : g, actEnd x * actEnd y - actEnd y * actEnd x = actEnd ⁅x, y⁆ := by
    intro x y; apply LinearMap.ext; intro z
    change UniversalEnvelopingAlgebra.ι ℂ x • (UniversalEnvelopingAlgebra.ι ℂ y • z) -
        UniversalEnvelopingAlgebra.ι ℂ y • (UniversalEnvelopingAlgebra.ι ℂ x • z) =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ • z
    rw [← mul_smul, ← mul_smul, ← sub_smul, iota_lie_eq, add_sub_cancel_left]
  have hrefl_le : ∀ (j : B.support) (nu : Module.Dual ℂ h),
      Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu) ≤
        Module.finrank ℂ (modWtSpace (g := g) (h := h) L (simpleRefl B j nu)) := by
    intro j nu
    have hj_nz : (j.1.1 : h → ℂ) ≠ 0 := LieSubalgebra.isNonZero_coe_root j.1
    obtain ⟨hj, ej, fj, ht, hej, hfj⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hj_nz
    have hhj : hj = (IsKilling.coroot j.1.1 : g) := ht.h_eq_coroot hj_nz hej hfj
    have hej_lnil : ∀ z : L, ∃ N : ℕ, (actEnd ej ^ N) z = 0 := by
      have hej_wt : ∀ (nu' : Module.Dual ℂ h) (z : L),
          z ∈ modWtSpace (g := g) (h := h) L nu' → ∃ N : ℕ, (actEnd ej ^ N) z = 0 := by
        intro nu' z hz
        by_cases h0 : z = 0
        · exact ⟨0, by simp [h0]⟩
        · have hne : modWtSpace (g := g) (h := h) L nu' ≠ ⊥ := fun hb =>
            h0 ((Submodule.mem_bot ℂ).mp (hb ▸ hz))
          have hpow_wt : ∀ n : ℕ, (actEnd ej ^ n) z ∈ modWtSpace (g := g) (h := h) L
              (nu' + (n : ℂ) • (j.1.1 : Module.Dual ℂ h)) := by
            intro n; induction n with
            | zero => simpa using hz
            | succ n ih =>
              intro x; rw [pow_succ']
              change (actEnd (x : g) * actEnd ej) ((actEnd ej ^ n) z) = _
              have hxe : ⁅(x : g), ej⁆ = j.1.1 x • ej :=
                IsKilling.lie_eq_smul_of_mem_rootSpace hej x
              have hc1 : actEnd (x : g) * actEnd ej =
                  actEnd ej * actEnd (x : g) + j.1.1 x • actEnd ej := by
                rw [sub_eq_iff_eq_add'.mp (hact_comm (x : g) ej), hxe, map_smul]
              rw [hc1, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
                show actEnd (x : g) ((actEnd ej ^ n) z) =
                  (nu' x + (n : ℂ) * j.1.1 x) • ((actEnd ej ^ n) z) from ih x,
                map_smul, ← add_smul]
              congr 1; simp [Nat.cast_add]; ring
          let N := domHeight B (hwt_dom nu' hne).1 + 1
          refine ⟨N, ?_⟩
          by_contra hne0
          have hneN : modWtSpace (g := g) (h := h) L
              (nu' + (N : ℂ) • (j.1.1 : Module.Dual ℂ h)) ≠ ⊥ := fun hb =>
            hne0 ((Submodule.mem_bot ℂ).mp (hb ▸ hpow_wt N))
          rcases (hwt_dom _ hneN).1 with ⟨c, hc⟩
          rcases (hwt_dom nu' hne).1 with ⟨c₀, hc₀⟩
          have h1 : mu - nu' = ∑ i : B.support,
              ((c i + if i = j then N else 0 : ℕ) : ℂ) • (i.1.1 : Module.Dual ℂ h) := by
            have hsp : mu - nu' = mu - (nu' + (N : ℂ) • (j.1.1 : Module.Dual ℂ h)) +
                (N : ℂ) • (j.1.1 : Module.Dual ℂ h) := by abel
            rw [hsp, hc]; simp [Nat.cast_add, add_smul, Finset.sum_add_distrib]
          have hht1 := domHeight_eq_of_sum B (hwt_dom nu' hne).1 _ h1
          have hle_N : N ≤ ∑ i : B.support, (c i + if i = j then N else 0) :=
            le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          omega
      let subE : Submodule ℂ L :=
        { carrier := {z | ∃ N : ℕ, (actEnd ej ^ N) z = 0}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := fun {a b} ⟨Na, ha⟩ ⟨Nb, hb⟩ => ⟨max Na Nb, by
            rw [map_add]
            have ha' : (actEnd ej ^ max Na Nb) a = 0 := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left Na Nb)
              rw [hk, add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
            have hb' : (actEnd ej ^ max Na Nb) b = 0 := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right Na Nb)
              rw [hk, add_comm, pow_add, Module.End.mul_apply, hb, map_zero]
            rw [ha', hb', add_zero]⟩
          smul_mem' := fun c a ⟨Na, ha⟩ => ⟨Na, by rw [map_smul, ha, smul_zero]⟩ }
      have htopE : subE = ⊤ := eq_top_iff.mpr (by
        rw [← hwt_top]; exact iSup_le fun nu' z hz => hej_wt nu' z hz)
      intro z; have hz : z ∈ (⊤ : Submodule ℂ L) := Submodule.mem_top; rwa [← htopE] at hz
    have hfj_vL : ∃ N : ℕ, (actEnd fj ^ N) vL = 0 := by
      rcases ((isDominantIntegral_iff_support B hΨ (lam := mu)).mp hmu) j with ⟨mj, hmj⟩
      have hpow : ∀ n : ℕ, (actEnd fj ^ n) vL =
          (UniversalEnvelopingAlgebra.ι ℂ fj ^ n) • vL := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; rfl
      exact ⟨mj + 1, (hpow (mj + 1)).trans
        (simpleHW_fj_pow_zero B hΨ mu j mj hmj ht hej hfj)⟩
    have hfj_lnil : ∀ z : L, ∃ N : ℕ, (actEnd fj ^ N) z = 0 := by
      have hleib : ∀ (n : ℕ) (x : g) (z : L),
          (actEnd fj ^ n) (actEnd x z) =
            ∑ a ∈ Finset.range (n + 1),
              (n.choose a : ℂ) • actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n - a)) z) := by
        intro n; induction n with
        | zero => intro x z; simp
        | succ n ih =>
          intro x z
          rw [pow_succ', Module.End.mul_apply, ih x z, map_sum]
          have hstep : ∀ a ∈ Finset.range (n + 1),
              actEnd fj ((n.choose a : ℂ) •
                actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n - a)) z)) =
              (n.choose a : ℂ) •
                actEnd ((toEnd ℂ g g fj ^ (a + 1)) x) ((actEnd fj ^ (n - a)) z) +
              (n.choose a : ℂ) •
                actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n - a + 1)) z) := by
            intro a _
            rw [map_smul, ← smul_add]
            congr 1
            have hc := sub_eq_iff_eq_add'.mp (hact_comm fj ((toEnd ℂ g g fj ^ a) x))
            change (actEnd fj * actEnd ((toEnd ℂ g g fj ^ a) x)) ((actEnd fj ^ (n - a)) z) = _
            rw [hc, LinearMap.add_apply, Module.End.mul_apply, add_comm]
            congr 1
            · rw [pow_succ', Module.End.mul_apply]; rfl
            · congr 1; rw [pow_succ', Module.End.mul_apply]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          have hs1 : ∑ a ∈ Finset.range (n + 1),
              (n.choose a : ℂ) •
                actEnd ((toEnd ℂ g g fj ^ (a + 1)) x) ((actEnd fj ^ (n - a)) z) =
              ∑ a ∈ Finset.range (n + 2),
                (if a = 0 then 0 else (n.choose (a - 1) : ℂ)) •
                  actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n + 1 - a)) z) := by
            rw [Finset.sum_range_succ' _ (n + 1)]
            simp
          have hs2 : ∑ a ∈ Finset.range (n + 1),
              (n.choose a : ℂ) •
                actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n - a + 1)) z) =
              ∑ a ∈ Finset.range (n + 2),
                (n.choose a : ℂ) •
                  actEnd ((toEnd ℂ g g fj ^ a) x) ((actEnd fj ^ (n + 1 - a)) z) := by
            rw [Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self, Nat.cast_zero, zero_smul,
              add_zero]
            refine Finset.sum_congr rfl fun a ha => ?_
            have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [show n - a + 1 = n + 1 - a by omega]
          rw [hs1, hs2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← add_smul]
          congr 1
          cases a with
          | zero => simp
          | succ a => rw [Nat.choose_succ_succ (n := n) (k := a), Nat.cast_add]; simp
      let Sf : Submodule (EnvAlg g) L :=
        { carrier := {z | ∃ N : ℕ, (actEnd fj ^ N) z = 0}
          add_mem' := fun {a b} ⟨Na, ha⟩ ⟨Nb, hb⟩ => ⟨max Na Nb, by
            have hpa : (actEnd fj ^ max Na Nb) a = 0 := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_max_left Na Nb)
              rw [hk, add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
            have hpb : (actEnd fj ^ max Na Nb) b = 0 := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_max_right Na Nb)
              rw [hk, add_comm, pow_add, Module.End.mul_apply, hb, map_zero]
            rw [map_add, hpa, hpb, add_zero]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := fun u => by
            let Au : Subalgebra ℂ (EnvAlg g) :=
              { carrier := {w | ∀ z : L, (∃ N : ℕ, (actEnd fj ^ N) z = 0) →
                  ∃ N : ℕ, (actEnd fj ^ N) (w • z) = 0}
                mul_mem' := fun {w₁ w₂} h₁ h₂ z hz => by rw [mul_smul]; exact h₁ _ (h₂ _ hz)
                one_mem' := fun z hz => by simpa using hz
                add_mem' := fun {w₁ w₂} h₁ h₂ z hz => by
                  rcases h₁ z hz with ⟨N₁, hN₁⟩
                  rcases h₂ z hz with ⟨N₂, hN₂⟩
                  refine ⟨max N₁ N₂, ?_⟩
                  rw [add_smul, map_add]
                  obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le (Nat.le_max_left N₁ N₂)
                  obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le (Nat.le_max_right N₁ N₂)
                  have h1 : (actEnd fj ^ max N₁ N₂) (w₁ • z) = 0 := by
                    rw [hk₁, add_comm N₁, pow_add, Module.End.mul_apply, hN₁, map_zero]
                  have h2 : (actEnd fj ^ max N₁ N₂) (w₂ • z) = 0 := by
                    rw [hk₂, add_comm N₂, pow_add, Module.End.mul_apply, hN₂, map_zero]
                  rw [h1, h2, add_zero]
                algebraMap_mem' := fun c z ⟨N, hN⟩ =>
                  ⟨N, by rw [algebraMap_smul, map_smul, hN, smul_zero]⟩ }
            have htopA : Au = ⊤ := by
              rw [eq_top_iff, ← pbw_ad_gen (L := g), Algebra.adjoin_le_iff]
              rintro _ ⟨x, rfl⟩ z ⟨Nz, hNz⟩
              rcases root_ad_nilpotent T j hfj x with ⟨Mx, hMx⟩
              refine ⟨Mx + Nz, ?_⟩
              change (actEnd fj ^ (Mx + Nz)) (actEnd x z) = 0
              rw [hleib]
              refine Finset.sum_eq_zero fun a _ => ?_
              by_cases ha : Mx ≤ a
              · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
                have h0 : (toEnd ℂ g g fj ^ (Mx + k)) x = 0 := by
                  rw [add_comm Mx, pow_add, Module.End.mul_apply]
                  exact (congrArg _ hMx).trans (map_zero _)
                rw [h0, map_zero, LinearMap.zero_apply, smul_zero]
              · have hge : Nz ≤ Mx + Nz - a := by omega
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
                rw [hk, add_comm Nz, pow_add, Module.End.mul_apply, hNz, map_zero, map_zero,
                  smul_zero]
            have hu : u ∈ (⊤ : Subalgebra ℂ (EnvAlg g)) := Algebra.mem_top
            rw [← htopA] at hu; exact hu }
      intro z
      let J' := maxVermaSub (g := g) (h := h) (Ψ := Ψ) mu
      let V' := Verma (g := g) (h := h) (Ψ := Ψ) mu
      obtain ⟨zV, rfl⟩ := Submodule.Quotient.mk_surjective J' z
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ zV
      have hu : (Submodule.Quotient.mk (Submodule.Quotient.mk u : V') : L) = u • vL :=
        congrArg (fun a => (Submodule.Quotient.mk (Submodule.Quotient.mk a : V') : L))
          (mul_one u).symm
      rw [hu]; exact Sf.smul_mem u hfj_vL
    have hnfj_lnil : ∀ z : L, ∃ N : ℕ, ((-actEnd fj) ^ N) z = 0 := fun z => by
      rcases hfj_lnil z with ⟨N, hN⟩
      exact ⟨N, by rw [← neg_one_smul ℂ (actEnd fj), smul_pow, LinearMap.smul_apply, hN, smul_zero]⟩
    let expE := lnilExp (actEnd ej) hej_lnil
    let expF := lnilExp (-actEnd fj) hnfj_lnil
    let theta : L →ₗ[ℂ] L := expE.comp (expF.comp expE)
    have htheta_inj : Function.Injective theta :=
      (lnilExp_injective _ hej_lnil).comp
        ((lnilExp_injective _ hnfj_lnil).comp (lnilExp_injective _ hej_lnil))
    have htheta_conj : ∀ (x : h) (z : L),
        actEnd (x : g) (theta z) =
          theta (actEnd ((x : g) - j.1.1 x • (IsKilling.coroot j.1.1 : g)) z) := by
      intro x z
      have h1 := sl2_theta_conj (actEnd ej) (actEnd fj) (actEnd hj) (actEnd (x : g)) (j.1.1 x)
        hej_lnil hnfj_lnil
        (by rw [hact_comm, ht.lie_e_f])
        (by rw [hact_comm, ht.lie_h_e_smul ℂ, map_smul])
        (by rw [hact_comm, ht.lie_lie_smul_f ℂ, map_neg, map_smul])
        (by rw [hact_comm]; exact (congrArg actEnd
          (IsKilling.lie_eq_smul_of_mem_rootSpace hej x)).trans (map_smul actEnd _ ej))
        (by rw [hact_comm]; exact (congrArg actEnd
          (IsKilling.lie_eq_smul_of_mem_rootSpace hfj x)).trans (map_smul actEnd _ fj))
        z
      rwa [hhj, ← map_smul, ← map_sub] at h1
    have hmap : ∀ z ∈ modWtSpace (g := g) (h := h) L nu,
        theta z ∈ modWtSpace (g := g) (h := h) L (simpleRefl B j nu) := by
      intro z hz x
      change actEnd (x : g) (theta z) = simpleRefl B j nu x • theta z
      rw [htheta_conj x z]
      have hact : actEnd ((x : g) - j.1.1 x • (IsKilling.coroot j.1.1 : g)) z =
          (simpleRefl B j nu x) • z := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        change UniversalEnvelopingAlgebra.ι ℂ (x : g) • z -
            j.1.1 x • (UniversalEnvelopingAlgebra.ι ℂ (IsKilling.coroot j.1.1 : g) • z) = _
        rw [hz x, hz (IsKilling.coroot j.1.1), smul_smul, ← sub_smul]
        congr 1; simp [simpleRefl_apply, mul_comm]
      rw [hact, map_smul]
    let fLin : modWtSpace (g := g) (h := h) L nu →ₗ[ℂ]
        modWtSpace (g := g) (h := h) L (simpleRefl B j nu) :=
      { toFun := fun z => ⟨theta z.1, hmap z.1 z.2⟩
        map_add' := fun a b => Subtype.ext (map_add theta a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul theta c a.1) }
    have hf_inj : Function.Injective fLin := fun a b hab =>
      Subtype.ext (htheta_inj (congrArg Subtype.val hab))
    have _ := hwt_fd (simpleRefl B j nu)
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  have hrefl_eq : ∀ (j : B.support) (nu : Module.Dual ℂ h),
      Module.finrank ℂ (modWtSpace (g := g) (h := h) L (simpleRefl B j nu)) =
        Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu) := fun j nu =>
    le_antisymm
      (by have h1 := hrefl_le j (simpleRefl B j nu); rwa [simpleRefl_self_apply B j nu] at h1)
      (hrefl_le j nu)
  have hweyl_eq : ∀ (w : weylGroup B) (nu : Module.Dual ℂ h),
      Module.finrank ℂ (modWtSpace (g := g) (h := h) L (w.1 nu)) =
        Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu) := fun w =>
    Subgroup.closure_induction
      (fun _ hx nu => by rcases hx with ⟨j, rfl⟩; exact hrefl_eq j nu)
      (fun _ => rfl)
      (fun u v _ _ hu hv nu => (hu (v nu)).trans (hv nu))
      (fun u _ hu nu => by have h1 := (hu (u.symm nu)).symm; rwa [u.apply_symm_apply] at h1)
      w.2
  exact hweyl_eq w nu

/-- Complete package for `SimpleHW μ` (`μ ∈ Λ⁺`): finite-dimensional, direct sum of weight spaces
with `dim L(μ)_μ = 1`, all weights integral and `≤ μ`, and Weyl-invariant weight multiplicities. -/
lemma simpleHW_properties (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu) :
    let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
    FiniteDimensional ℂ L ∧
    Module.finrank ℂ (modWtSpace (g := g) (h := h) L mu) = 1 ∧
    (∀ nu : Module.Dual ℂ h, modWtSpace (g := g) (h := h) L nu ≠ ⊥ →
      domLe B nu mu ∧ IsIntegralWt B nu) ∧
    (∀ (w : weylGroup B) (nu : Module.Dual ℂ h),
      Module.finrank ℂ (modWtSpace (g := g) (h := h) L (w.1 nu)) =
        Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu)) ∧
    (∃ S : Finset (Module.Dual ℂ h),
      (⨆ nu ∈ S, modWtSpace (g := g) (h := h) L nu) = ⊤) := by
  classical
  let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
  rcases simpleHW_base B hΨ mu hmu with ⟨hwt_fd, hwt_mu_dim, hwt_dom, hwt_top⟩
  have hweyl_eq := simpleHW_weyl B hΨ mu hmu
  have _ : Finite (weylGroup B) := weylGroup_finite B
  let _ : Fintype (weylGroup B) := Fintype.ofFinite (weylGroup B)
  have hwt_set_fin : {nu : Module.Dual ℂ h | modWtSpace (g := g) (h := h) L nu ≠ ⊥}.Finite := by
    let domS := {nu' : Module.Dual ℂ h | IsDominantIntegral g h Ψ nu' ∧ domLe B nu' mu}
    have hdomS_fin : domS.Finite := dom_below_finite B hΨ mu hmu
    let allOrb := ⋃ nu' ∈ domS, Set.range (fun w : weylGroup B => w.1 nu')
    have hall_fin : allOrb.Finite :=
      hdomS_fin.biUnion fun _ _ => Set.finite_range _
    refine hall_fin.subset fun nu hnu => ?_
    have hne_orb : ∀ w : weylGroup B, modWtSpace (g := g) (h := h) L (w.1 nu) ≠ ⊥ := by
      intro w hb
      have _ := hwt_fd nu
      have hpos : 0 < Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu) := by
        obtain ⟨x, hx, hxn⟩ : ∃ x ∈ modWtSpace (g := g) (h := h) L nu, x ≠ 0 := by
          by_contra! hall
          exact hnu ((eq_bot_iff).mpr fun x hx => (Submodule.mem_bot ℂ).mpr (hall x hx))
        have _ : Nontrivial (modWtSpace (g := g) (h := h) L nu) :=
          ⟨⟨0, Submodule.zero_mem _⟩, ⟨x, hx⟩, fun he => hxn (congrArg Subtype.val he).symm⟩
        exact Module.finrank_pos
      rw [← hweyl_eq w nu, hb, finrank_bot] at hpos
      omega
    have hle_orb : ∀ w : weylGroup B, domLe B (w.1 nu) mu := fun w => (hwt_dom _ (hne_orb w)).1
    let htFn : weylGroup B → ℕ := fun w => domHeight B (hle_orb w)
    obtain ⟨w₀, _, hw₀_min⟩ := Finset.exists_min_image Finset.univ htFn Finset.univ_nonempty
    let nu' := w₀.1 nu
    have hnu'_dom : IsDominantIntegral g h Ψ nu' := by
      rw [isDominantIntegral_iff_support B hΨ]
      intro j
      rcases (hwt_dom nu' (hne_orb w₀)).2 j with ⟨z, hz⟩
      have hz_nn : 0 ≤ z := by
        by_contra hneg
        push Not at hneg
        let w₁ : weylGroup B := ⟨simpleRefl B j, simpleRefl_mem_weylGroup B j⟩ * w₀
        have hw₁ : w₁.1 nu = nu' - (z : ℂ) • (j.1.1 : Module.Dual ℂ h) := by
          change simpleRefl B j nu' = _
          rw [simpleRefl_apply, hz]
        rcases hle_orb w₁ with ⟨c₁, hc₁⟩
        have hnu'_c : mu - nu' =
            ∑ i : B.support,
              (((c₁ i + if i = j then (-z).toNat else 0 : ℕ) : ℂ)) •
                (i.1.1 : Module.Dual ℂ h) := by
          have hz_nat : ((-z).toNat : ℂ) = -(z : ℂ) := by
            have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have h1 : mu - nu' = (mu - w₁.1 nu) + (-(z : ℂ)) • (j.1.1 : Module.Dual ℂ h) := by
            rw [hw₁, neg_smul]; abel
          rw [h1, hc₁, ← hz_nat]
          simp [Nat.cast_add, add_smul, Finset.sum_add_distrib]
        have hht₀ := domHeight_eq_of_sum B (hle_orb w₀) _ hnu'_c
        have hht₁ := domHeight_eq_of_sum B (hle_orb w₁) c₁ hc₁
        have hle_min : htFn w₀ ≤ htFn w₁ := hw₀_min w₁ (Finset.mem_univ w₁)
        simp only [htFn, hht₀, hht₁, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at hle_min
        have hpos_z : 0 < (-z).toNat := by omega
        omega
      refine ⟨z.toNat, ?_⟩
      rw [hz]
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nn
      exact_mod_cast this.symm
    refine Set.mem_iUnion₂.mpr ⟨nu', ⟨hnu'_dom, hle_orb w₀⟩, w₀⁻¹, ?_⟩
    change w₀⁻¹.1 (w₀.1 nu) = nu
    exact w₀.1.symm_apply_apply nu
  let S : Finset (Module.Dual ℂ h) := hwt_set_fin.toFinset
  have hS_top : (⨆ nu ∈ S, modWtSpace (g := g) (h := h) L nu) = ⊤ := by
    rw [eq_top_iff, ← hwt_top]
    refine iSup_le fun nu => ?_
    by_cases hbot : modWtSpace (g := g) (h := h) L nu = ⊥
    · rw [hbot]; exact bot_le
    · exact le_iSup₂_of_le nu (hwt_set_fin.mem_toFinset.mpr hbot) le_rfl
  have hL_fd : FiniteDimensional ℂ L := by
    have hfin_sup : Module.Finite ℂ (↥(⨆ nu ∈ S, modWtSpace (g := g) (h := h) L nu)) := by
      have hsub : ∀ s : Finset (Module.Dual ℂ h),
          Module.Finite ℂ (↥(⨆ nu ∈ s, modWtSpace (g := g) (h := h) L nu)) := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          have hb : (⨆ nu ∈ (∅ : Finset (Module.Dual ℂ h)),
              modWtSpace (g := g) (h := h) L nu) = ⊥ := by simp
          rw [hb]; infer_instance
        | insert a s _ ih =>
          rw [Finset.iSup_insert]
          have _ := hwt_fd a
          exact Submodule.finiteDimensional_sup _ _
      exact hsub S
    rw [hS_top] at hfin_sup
    exact Module.Finite.equiv Submodule.topEquiv
  exact ⟨hL_fd, hwt_mu_dim, hwt_dom, hweyl_eq, ⟨S, hS_top⟩⟩

lemma weyl_dom_le (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    {mu : Module.Dual ℂ h} (hmu : IsDominantIntegral g h Ψ mu) (w : weylGroup B) :
    domLe B (w.1 mu) mu := by
  rcases simpleHW_properties B hΨ mu hmu with ⟨_, hdim1, hdom, hweyl, _⟩
  have hne : modWtSpace (g := g) (h := h) (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) (w.1 mu) ≠ ⊥ := by
    intro hb
    have hw := hweyl w mu
    rw [hb, finrank_bot, hdim1] at hw
    exact zero_ne_one hw
  exact (hdom (w.1 mu) hne).1

/-- Formal character of `SimpleHW μ` as a finitely supported function `h* →₀ ℂ`. -/
noncomputable def formalChar (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu) :
    Module.Dual ℂ h →₀ ℂ := by
  classical
  let S := Classical.choose (simpleHW_properties B hΨ mu hmu).2.2.2.2
  exact ∑ nu ∈ S, Finsupp.single nu
    (Module.finrank ℂ
      (modWtSpace (g := g) (h := h) (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu) : ℂ)

lemma formalChar_apply (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu) (nu : Module.Dual ℂ h) :
    formalChar B hΨ mu hmu nu =
      (Module.finrank ℂ
        (modWtSpace (g := g) (h := h) (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu) nu) : ℂ) := by
  classical
  let L := SimpleHW (g := g) (h := h) (Ψ := Ψ) mu
  let S := Classical.choose (simpleHW_properties B hΨ mu hmu).2.2.2.2
  have hS : (⨆ a ∈ S, modWtSpace (g := g) (h := h) L a) = ⊤ :=
    Classical.choose_spec (simpleHW_properties B hΨ mu hmu).2.2.2.2
  have hval : formalChar B hΨ mu hmu nu =
      if nu ∈ S then (Module.finrank ℂ (modWtSpace (g := g) (h := h) L nu) : ℂ) else 0 := by
    simp [formalChar, S, L, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hval]
  split_ifs with hmem
  · rfl
  · symm
    suffices hbot : modWtSpace (g := g) (h := h) L nu = ⊥ by rw [hbot, finrank_bot, Nat.cast_zero]
    rw [eq_bot_iff]
    intro z hz
    have hsup : z ∈ ⨆ (a : Module.Dual ℂ h) (_ : a ≠ nu), modWtSpace (g := g) (h := h) L a := by
      have hzS : z ∈ ⨆ a ∈ S, modWtSpace (g := g) (h := h) L a := hS.symm ▸ Submodule.mem_top
      exact (iSup₂_le (fun a ha => le_iSup₂_of_le a (fun he : a = nu => hmem (he ▸ ha)) le_rfl) :
        (⨆ a ∈ S, modWtSpace (g := g) (h := h) L a) ≤ _) hzS
    exact Submodule.disjoint_def.mp ((modWtSpace_iSupIndep (g := g) (h := h) L) nu) z hz hsup

/-- Every Weyl-orbit sum `∑_{w : W} 1_{w μ}` (`μ ∈ Λ⁺`) lies in the `ℂ`-span of formal characters
`formalChar B hΨ μ' hμ'` (`μ' ∈ Λ⁺`). -/
lemma orbit_sum_mem_span_formalChar (B : (IsKilling.rootSystem h).Base)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (mu : Module.Dual ℂ h) (hmu : IsDominantIntegral g h Ψ mu) :
    haveI : Finite (weylGroup B) := weylGroup_finite B
    letI : Fintype (weylGroup B) := Fintype.ofFinite (weylGroup B)
    (∑ w : weylGroup B, Finsupp.single (w.1 mu) (1 : ℂ)) ∈
      Submodule.span ℂ
        {ch : Module.Dual ℂ h →₀ ℂ |
          ∃ (mu' : Module.Dual ℂ h) (hmu' : IsDominantIntegral g h Ψ mu'),
            ch = formalChar B hΨ mu' hmu'} := by
  classical
  have _ : Finite (weylGroup B) := weylGroup_finite B
  let _ : Fintype (weylGroup B) := Fintype.ofFinite (weylGroup B)
  let SpanCh := Submodule.span ℂ
    {ch : Module.Dual ℂ h →₀ ℂ |
      ∃ (mu' : Module.Dual ℂ h) (hmu' : IsDominantIntegral g h Ψ mu'),
        ch = formalChar B hΨ mu' hmu'}
  -- Strong induction on the finite cardinality `|{ν' ∈ Λ⁺ | domLe B ν' ν}|` for any W-invariant
  -- integral-weight finsupp!
  have hgen : ∀ (n : ℕ) (f : Module.Dual ℂ h →₀ ℂ),
      (∀ (w : weylGroup B) (nu : Module.Dual ℂ h), f (w.1 nu) = f nu) →
      (∀ nu ∈ f.support, IsIntegralWt B nu) →
      (∃ S : Finset (Module.Dual ℂ h), S.card ≤ n ∧
        (∀ a ∈ S, IsDominantIntegral g h Ψ a) ∧
        (∀ a ∈ f.support, IsDominantIntegral g h Ψ a → a ∈ S) ∧
        (∀ a ∈ S, ∀ b : Module.Dual ℂ h, IsDominantIntegral g h Ψ b → domLe B b a → b ∈ S)) →
      f ∈ SpanCh := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hW hint ⟨S, hScard, hSdom, hfsup, hSdown⟩
      by_cases hf0 : f = 0
      · subst hf0; exact Submodule.zero_mem _
      · -- Show `f.support` contains a dominant weight: pick any `nu₀ ∈ f.support`, apply `W`
        have hex_dom : ∃ a ∈ S, f a ≠ 0 := by
          obtain ⟨nu₀, hnu₀⟩ := Finsupp.support_nonempty_iff.mpr hf0
          -- Maximize `dualKilling (w nu₀) (2 • ρ)` over the finite group `W`!
          let rho2 : Module.Dual ℂ h := 2 • ∑ i : B.support, fundWt B i
          have hrat : ∀ w : weylGroup B, ∃ q : ℚ, dualKilling (w.1 nu₀) rho2 = (q : ℂ) := by
            intro w
            have hwint := isIntegralWt_weyl B w (hint nu₀ hnu₀)
            choose qf hqf using fun i : B.support => dualKilling_integral_fundWt_rat B hwint i
            refine ⟨2 * ∑ i : B.support, qf i, ?_⟩
            have hr2 : rho2 = (2 : ℂ) • ∑ i : B.support, fundWt B i := by
              simp only [rho2, two_smul]
            rw [hr2, dualKilling_smul_right, dualKilling_sum_right]
            simp only [hqf]; push_cast; rfl
          choose qf hqf using hrat
          obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image Finset.univ qf Finset.univ_nonempty
          let a := w₀.1 nu₀
          have ha_dom : IsDominantIntegral g h Ψ a := by
            rw [isDominantIntegral_iff_support B hΨ]
            intro j
            rcases isIntegralWt_weyl B w₀ (hint nu₀ hnu₀) j with ⟨z, hz⟩
            have hznn : 0 ≤ z := by
              by_contra hneg; push Not at hneg
              let w₁ : weylGroup B := ⟨simpleRefl B j, simpleRefl_mem_weylGroup B j⟩ * w₀
              rcases root_dualKilling_self_rat_pos j.1 with ⟨qj, hqj_pos, hqj⟩
              have hj_rho : dualKilling (j.1.1 : Module.Dual ℂ h) rho2 = (qj : ℂ) := by
                have hr2 : rho2 = (2 : ℂ) • ∑ i : B.support, fundWt B i := by
                  simp only [rho2, two_smul]
                rw [hr2, dualKilling_smul_right, dualKilling_sum_right]
                have ht : ∀ i : B.support,
                    dualKilling (j.1.1 : Module.Dual ℂ h) (fundWt B i) =
                      if i = j then (qj : ℂ) / 2 else 0 := by
                  intro i; rw [dualKilling_comm, dualKilling_fundWt_simple]
                  split_ifs with hij
                  · subst hij; rw [hqj]
                  · rfl
                simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                ring
              have h1C : (qf w₁ : ℂ) = (qf w₀ : ℂ) - (z : ℂ) * (qj : ℂ) := by
                rw [← hqf w₁, ← hqf w₀, ← hj_rho]
                change dualKilling (simpleRefl B j a) rho2 = _
                rw [simpleRefl_apply, dualKilling_sub_left, dualKilling_smul_left, hz]
              have h1Q : qf w₁ = qf w₀ - (z : ℚ) * qj := by exact_mod_cast h1C
              have hle : qf w₁ ≤ qf w₀ := hw₀ w₁ (Finset.mem_univ w₁)
              have hneg_prod : (z : ℚ) * qj < 0 :=
                mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) hqj_pos
              linarith
            refine ⟨z.toNat, ?_⟩
            rw [hz]
            have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznn
            exact_mod_cast this.symm
          have hfa : f a ≠ 0 := by
            rw [hW w₀ nu₀]; exact Finsupp.mem_support_iff.mp hnu₀
          exact ⟨a, hfsup a (Finsupp.mem_support_iff.mpr hfa) ha_dom, hfa⟩
        -- Pick a `domLe`-maximal element `a₀` of `S`!
        have hex_max : ∃ a₀ ∈ S, ∀ b ∈ S, domLe B a₀ b → b = a₀ := by
          have hSne : S.Nonempty := by rcases hex_dom with ⟨a, ha, _⟩; exact ⟨a, ha⟩
          let rho2 : Module.Dual ℂ h := 2 • ∑ i : B.support, fundWt B i
          have hrat : ∀ a : S, ∃ q : ℚ, dualKilling a.1 rho2 = (q : ℂ) := by
            intro a
            have haint := isIntegralWt_of_dom B hΨ (hSdom a.1 a.2)
            choose qf hqf using fun i => dualKilling_integral_fundWt_rat B haint i
            refine ⟨2 * ∑ i : B.support, qf i, ?_⟩
            have hr2 : rho2 = (2 : ℂ) • ∑ i : B.support, fundWt B i := by
              simp only [rho2, two_smul]
            rw [hr2, dualKilling_smul_right, dualKilling_sum_right]
            simp only [hqf]; push_cast; rfl
          choose qf hqf using hrat
          have _ : Nonempty S := hSne.to_subtype
          obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ qf Finset.univ_nonempty
          refine ⟨a₀.1, a₀.2, fun b hb hle => ?_⟩
          rcases hle with ⟨c, hc⟩
          choose qr hqr_pos hqr_eq using fun j : B.support => root_dualKilling_self_rat_pos j.1
          have hj_rho : ∀ j : B.support,
              dualKilling (j.1.1 : Module.Dual ℂ h) rho2 = (qr j : ℂ) := by
            intro j
            have hr2 : rho2 = (2 : ℂ) • ∑ i : B.support, fundWt B i := by
              simp only [rho2, two_smul]
            rw [hr2, dualKilling_smul_right, dualKilling_sum_right]
            have ht : ∀ i : B.support,
                dualKilling (j.1.1 : Module.Dual ℂ h) (fundWt B i) =
                  if i = j then (qr j : ℂ) / 2 else 0 := by
              intro i; rw [dualKilling_comm, dualKilling_fundWt_simple]
              split_ifs with hij
              · rw [hij, hqr_eq j]
              · rfl
            simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            ring
          have hdiffC : (qf ⟨b, hb⟩ : ℂ) - (qf a₀ : ℂ) =
              ∑ j : B.support, (c j : ℂ) * (qr j : ℂ) := by
            rw [← hqf ⟨b, hb⟩, ← hqf a₀, ← dualKilling_sub_left, hc, dualKilling_sum_left]
            exact Finset.sum_congr rfl fun j _ => by rw [dualKilling_smul_left, hj_rho j]
          have hdiffQ : qf ⟨b, hb⟩ - qf a₀ = ∑ j : B.support, (c j : ℚ) * qr j := by
            exact_mod_cast hdiffC
          have hleQ : qf ⟨b, hb⟩ ≤ qf a₀ := ha₀ ⟨b, hb⟩ (Finset.mem_univ _)
          have hall0 : ∀ j : B.support, c j = 0 := by
            intro j
            have h1 : (c j : ℚ) * qr j ≤ 0 :=
              (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hqr_pos i).le)
                (Finset.mem_univ j)).trans (by linarith)
            have h2 : 0 ≤ (c j : ℚ) * qr j := mul_nonneg (Nat.cast_nonneg _) (hqr_pos j).le
            have hz := (mul_eq_zero.mp (le_antisymm h1 h2)).resolve_right (ne_of_gt (hqr_pos j))
            exact_mod_cast hz
          have h0 : b - a₀.1 = 0 := by
            rw [hc]; exact Finset.sum_eq_zero fun j _ => by simp [hall0 j]
          exact sub_eq_zero.mp h0
        rcases hex_max with ⟨a₀, ha₀_mem, ha₀_max⟩
        have ha₀_dom : IsDominantIntegral g h Ψ a₀ := hSdom a₀ ha₀_mem
        rcases simpleHW_properties B hΨ a₀ ha₀_dom with ⟨_, hdim1, hdom_a₀, hweyl_a₀, _⟩
        let ch₀ := formalChar B hΨ a₀ ha₀_dom
        let f' : Module.Dual ℂ h →₀ ℂ := f - f a₀ • ch₀
        let S' : Finset (Module.Dual ℂ h) := S.erase a₀
        have hcard' : S'.card < n := by
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, ha₀_mem⟩
          rw [Finset.card_erase_of_mem ha₀_mem]; omega
        have hf'_W : ∀ (w : weylGroup B) (nu : Module.Dual ℂ h), f' (w.1 nu) = f' nu := by
          intro w nu
          simp only [f', ch₀, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, hW w nu, formalChar_apply, hweyl_a₀ w nu]
        have hf'_int : ∀ nu ∈ f'.support, IsIntegralWt B nu := by
          intro nu hnu
          rcases Finset.mem_union.mp (Finsupp.support_sub hnu) with h1 | h2
          · exact hint nu h1
          · have hch_ne : ch₀ nu ≠ 0 :=
              Finsupp.mem_support_iff.mp (Finsupp.support_smul h2)
            rw [formalChar_apply] at hch_ne
            have hne_bot : modWtSpace (g := g) (h := h)
                (SimpleHW (g := g) (h := h) (Ψ := Ψ) a₀) nu ≠ ⊥ := by
              intro hb; rw [hb, finrank_bot, Nat.cast_zero] at hch_ne; exact hch_ne rfl
            exact (hdom_a₀ nu hne_bot).2
        have hf'_sup : ∀ a ∈ f'.support, IsDominantIntegral g h Ψ a → a ∈ S' := by
          intro a ha hadom
          have hane : a ≠ a₀ := by
            intro heq; subst heq
            apply Finsupp.mem_support_iff.mp ha
            simp [f', ch₀, formalChar_apply, hdim1]
          refine Finset.mem_erase.mpr ⟨hane, ?_⟩
          rcases Finset.mem_union.mp (Finsupp.support_sub ha) with h1 | h2
          · exact hfsup a h1 hadom
          · have hch_ne : ch₀ a ≠ 0 := Finsupp.mem_support_iff.mp (Finsupp.support_smul h2)
            rw [formalChar_apply] at hch_ne
            have hne_bot : modWtSpace (g := g) (h := h)
                (SimpleHW (g := g) (h := h) (Ψ := Ψ) a₀) a ≠ ⊥ := by
              intro hb; rw [hb, finrank_bot, Nat.cast_zero] at hch_ne; exact hch_ne rfl
            exact hSdown a₀ ha₀_mem a hadom (hdom_a₀ a hne_bot).1
        have hS'_down : ∀ a ∈ S', ∀ b : Module.Dual ℂ h,
            IsDominantIntegral g h Ψ b → domLe B b a → b ∈ S' := by
          intro a ha b hbdom hle
          have haS : a ∈ S := (Finset.mem_erase.mp ha).2
          have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          have hbS : b ∈ S := hSdown a haS b hbdom hle
          have hbne : b ≠ a₀ := fun heq => hane (ha₀_max a haS (heq ▸ hle))
          exact Finset.mem_erase.mpr ⟨hbne, hbS⟩
        have hf'_mem : f' ∈ SpanCh :=
          ih S'.card hcard' f' hf'_W hf'_int
            ⟨S', le_rfl, fun a ha => hSdom a (Finset.mem_erase.mp ha).2, hf'_sup, hS'_down⟩
        have hch_mem : ch₀ ∈ SpanCh := Submodule.subset_span ⟨a₀, ha₀_dom, rfl⟩
        have hfeq : f = f' + f a₀ • ch₀ := by simp [f']
        rw [hfeq]
        exact SpanCh.add_mem hf'_mem (SpanCh.smul_mem _ hch_mem)
  let orb : Module.Dual ℂ h →₀ ℂ := ∑ w : weylGroup B, Finsupp.single (w.1 mu) (1 : ℂ)
  let S₀ : Finset (Module.Dual ℂ h) := (dom_below_finite B hΨ mu hmu).toFinset
  refine hgen S₀.card orb ?_ ?_ ⟨S₀, le_rfl, ?_, ?_, ?_⟩
  · intro w₀ nu
    simp only [orb, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_bij (fun w _ => w₀⁻¹ * w) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => mul_left_cancel h)
      (fun w _ => ⟨w₀ * w, Finset.mem_univ _, by simp⟩)
      (fun w _ => by
        have hiff : w.1 mu = w₀.1 nu ↔ (w₀⁻¹ * w).1 mu = nu := by
          constructor
          · intro h1; change w₀.1.symm (w.1 mu) = nu; rw [h1, w₀.1.symm_apply_apply]
          · intro h1; have h2 : w₀.1 (w₀.1.symm (w.1 mu)) = w₀.1 nu := congrArg w₀.1 h1
            rwa [w₀.1.apply_symm_apply] at h2
        by_cases h1 : w.1 mu = w₀.1 nu
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)])
  · intro nu hnu
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hnu) with ⟨w, _, hwnu⟩
    have heq : nu = w.1 mu := Finset.mem_singleton.mp (Finsupp.support_single_subset hwnu)
    rw [heq]; exact isIntegralWt_weyl B w (isIntegralWt_of_dom B hΨ hmu)
  · intro a ha; exact ((Set.Finite.mem_toFinset _).mp ha).1
  · intro a ha hadom
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum ha) with ⟨w, _, hwa⟩
    have heq : a = w.1 mu := Finset.mem_singleton.mp (Finsupp.support_single_subset hwa)
    refine (Set.Finite.mem_toFinset _).mpr ⟨hadom, ?_⟩
    rw [heq]; exact weyl_dom_le B hΨ hmu w
  · intro a ha b hbdom hle
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨hbdom, domLe_trans B hle ((Set.Finite.mem_toFinset _).mp ha).2⟩

end VermaAndSimple

/-! ## Section 5: Trace central elements, Harish-Chandra surjectivity, and single separator D -/

section SurjectivityAndSeparator

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
variable {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra]

/-- Dual triangular basis `triDual` of `g`: `E_0..E_{m-1}, H'_0..H'_{r-1}, F_0..F_{m-1}`, satisfying
`killingForm ℂ g (triDual a) (triBasis b) = δ_{ab}`. -/
noncomputable def TriData.triDualVec {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (idx : Fin (T.m + T.r + T.m)) : g :=
  if h1 : idx.1 < T.m then
    T.E ⟨idx.1, h1⟩
  else if h2 : idx.1 < T.m + T.r then
    (T.bH' ⟨idx.1 - T.m, by omega⟩ : g)
  else
    T.F ⟨idx.1 - (T.m + T.r), by omega⟩

lemma TriData.killing_triDual_triBasis {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (a b : Fin (T.m + T.r + T.m)) :
    killingForm ℂ g (T.triDualVec a) (T.triBasis b) = if a = b then 1 else 0 := by
  have horth : ∀ {χ₁ χ₂ : h → ℂ} {x y : g},
      x ∈ genWeightSpace g χ₁ → y ∈ genWeightSpace g χ₂ → χ₁ + χ₂ ≠ 0 →
      killingForm ℂ g x y = 0 := fun hx hy hne =>
    LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero (K := ℂ) (L := g) (H := h) hx hy hne
  have hpos_ne0 : ∀ p : Fin T.m, ((T.posRoot p).1.1 : h → ℂ) ≠ 0 := fun p =>
    LieSubalgebra.isNonZero_coe_root (T.posRoot p).1
  have hEF : ∀ p₁ p₂ : Fin T.m,
      killingForm ℂ g (T.E p₁) (T.F p₂) = if p₁ = p₂ then 1 else 0 := by
    intro p₁ p₂
    by_cases hp : p₁ = p₂
    · subst hp; simp [T.hEF_kill p₁]
    · rw [if_neg hp]
      refine horth (T.hE_mem p₁) (T.hF_mem p₂) fun h0 => hp ?_
      apply T.posRoot.injective; apply Subtype.ext; apply Subtype.ext; ext x
      have := congrFun h0 x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      linear_combination this
  have hFE : ∀ p₁ p₂ : Fin T.m,
      killingForm ℂ g (T.F p₁) (T.E p₂) = if p₁ = p₂ then 1 else 0 := by
    intro p₁ p₂
    rw [LieModule.traceForm_comm ℂ g g, hEF p₂ p₁]
    simp [eq_comm]
  have hEE : ∀ p₁ p₂ : Fin T.m, killingForm ℂ g (T.E p₁) (T.E p₂) = 0 := fun p₁ p₂ =>
    horth (T.hE_mem p₁) (T.hE_mem p₂) fun h0 =>
      T.pos_ne_neg p₁ p₂ (funext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.zero_apply] at this
        change (T.posRoot p₁).1.1 x = -((T.posRoot p₂).1.1 x); linear_combination this)
  have hFF : ∀ p₁ p₂ : Fin T.m, killingForm ℂ g (T.F p₁) (T.F p₂) = 0 := fun p₁ p₂ =>
    horth (T.hF_mem p₁) (T.hF_mem p₂) fun h0 =>
      T.pos_ne_neg p₁ p₂ (funext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
        change (T.posRoot p₁).1.1 x = -((T.posRoot p₂).1.1 x); linear_combination -this)
  have hHmem : ∀ x : h, (x : g) ∈ genWeightSpace g (0 : h → ℂ) := fun x => by
    change (x : g) ∈ rootSpace h 0; rw [LieAlgebra.rootSpace_zero_eq]; exact x.2
  rw [T.triBasis_apply]
  by_cases ha1 : a.1 < T.m
  · have hda : T.triDualVec a = T.E ⟨a.1, ha1⟩ := by simp [triDualVec, ha1]
    rw [hda]
    by_cases hb1 : b.1 < T.m
    · have hvb : T.triVec b = T.F ⟨b.1, hb1⟩ := by simp [triVec, hb1]
      rw [hvb, hEF]
      have hiff : (⟨a.1, ha1⟩ : Fin T.m) = ⟨b.1, hb1⟩ ↔ a = b := by simp [Fin.ext_iff]
      simp [hiff]
    · by_cases hb2 : b.1 < T.m + T.r
      · have hvb : T.triVec b = (T.bH ⟨b.1 - T.m, by omega⟩ : g) := by simp [triVec, hb1, hb2]
        have hne : a ≠ b := fun h1 => by subst h1; omega
        rw [hvb, if_neg hne]; exact horth (T.hE_mem _) (hHmem _) (by simp [hpos_ne0])
      · have hvb : T.triVec b = T.E ⟨b.1 - (T.m + T.r), by omega⟩ := by simp [triVec, hb1, hb2]
        have hne : a ≠ b := fun h1 => by subst h1; omega
        rw [hvb, if_neg hne]; exact hEE _ _
  · by_cases ha2 : a.1 < T.m + T.r
    · have hda : T.triDualVec a = (T.bH' ⟨a.1 - T.m, by omega⟩ : g) := by
        simp [triDualVec, ha1, ha2]
      rw [hda]
      by_cases hb1 : b.1 < T.m
      · have hvb : T.triVec b = T.F ⟨b.1, hb1⟩ := by simp [triVec, hb1]
        have hne : a ≠ b := fun h1 => by subst h1; omega
        rw [hvb, if_neg hne]; exact horth (hHmem _) (T.hF_mem _) (by simp [hpos_ne0])
      · by_cases hb2 : b.1 < T.m + T.r
        · have hvb : T.triVec b = (T.bH ⟨b.1 - T.m, by omega⟩ : g) := by simp [triVec, hb1, hb2]
          rw [hvb, T.killing_bH'_bH]
          have hiff : (⟨a.1 - T.m, by omega⟩ : Fin T.r) = ⟨b.1 - T.m, by omega⟩ ↔ a = b := by
            simp [Fin.ext_iff]; omega
          simp [hiff]
        · have hvb : T.triVec b = T.E ⟨b.1 - (T.m + T.r), by omega⟩ := by simp [triVec, hb1, hb2]
          have hne : a ≠ b := fun h1 => by subst h1; omega
          rw [hvb, if_neg hne]; exact horth (hHmem _) (T.hE_mem _) (by simp [hpos_ne0])
    · have hda : T.triDualVec a = T.F ⟨a.1 - (T.m + T.r), by omega⟩ := by
        simp [triDualVec, ha1, ha2]
      rw [hda]
      by_cases hb1 : b.1 < T.m
      · have hvb : T.triVec b = T.F ⟨b.1, hb1⟩ := by simp [triVec, hb1]
        have hne : a ≠ b := fun h1 => by subst h1; omega
        rw [hvb, if_neg hne]; exact hFF _ _
      · by_cases hb2 : b.1 < T.m + T.r
        · have hvb : T.triVec b = (T.bH ⟨b.1 - T.m, by omega⟩ : g) := by simp [triVec, hb1, hb2]
          have hne : a ≠ b := fun h1 => by subst h1; omega
          rw [hvb, if_neg hne]; exact horth (T.hF_mem _) (hHmem _) (by simp [hpos_ne0])
        · have hvb : T.triVec b = T.E ⟨b.1 - (T.m + T.r), by omega⟩ := by simp [triVec, hb1, hb2]
          rw [hvb, hFE]
          have hiff : (⟨a.1 - (T.m + T.r), by omega⟩ : Fin T.m) =
              ⟨b.1 - (T.m + T.r), by omega⟩ ↔ a = b := by
            simp [Fin.ext_iff]; omega
          simp [hiff]

lemma TriData.repr_triBasis_eq_killing {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (z : g) (a : Fin (T.m + T.r + T.m)) :
    T.triBasis.repr z a = killingForm ℂ g (T.triDualVec a) z := by
  conv_rhs => rw [← T.triBasis.sum_repr z]
  simp only [map_sum, map_smul, T.killing_triDual_triBasis, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma TriData.sum_killing_triDualVec {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (z : g) :
    ∑ a : Fin (T.m + T.r + T.m), killingForm ℂ g z (T.triBasis a) • T.triDualVec a = z := by
  have hkill_eq : ∀ b : Fin (T.m + T.r + T.m),
      killingForm ℂ g
        (∑ a : Fin (T.m + T.r + T.m), killingForm ℂ g z (T.triBasis a) • T.triDualVec a - z)
        (T.triBasis b) = 0 := by
    intro b
    simp [map_sub, map_sum, map_smul, T.killing_triDual_triBasis]
  have hker : ∑ a : Fin (T.m + T.r + T.m), killingForm ℂ g z (T.triBasis a) • T.triDualVec a - z ∈
      LinearMap.ker (killingForm ℂ g) := by
    rw [LinearMap.mem_ker]
    apply T.triBasis.ext
    intro b; exact hkill_eq b
  rw [LinearMap.separatingLeft_iff_ker_eq_bot.mp (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g).1, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- Degree-`k` trace central element `Z_{V, k} ∈ Z(U(g))` attached to a finite-dimensional
`U(g)`-module `V`. -/
noncomputable def TriData.traceCenter {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (EnvAlg g) V] [IsScalarTower ℂ (EnvAlg g) V] (k : ℕ) : EnvCenter g := by
  let N := T.m + T.r + T.m
  let rho : g →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun x =>
        { toFun := fun v => UniversalEnvelopingAlgebra.ι ℂ x • v
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun c a => by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul (EnvAlg g) c, ← mul_smul, ← Algebra.commutes,
              mul_smul, algebraMap_smul] }
      map_add' := fun x y => LinearMap.ext fun v => by
        change UniversalEnvelopingAlgebra.ι ℂ (x + y) • v = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c x => LinearMap.ext fun v => by
        change UniversalEnvelopingAlgebra.ι ℂ (c • x) • v = _
        rw [map_smul, Algebra.smul_def, mul_smul, algebraMap_smul]; rfl }
  have hrho_lie : ∀ x y : g, rho ⁅x, y⁆ = rho x * rho y - rho y * rho x := fun x y =>
    LinearMap.ext fun v => by
      change UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ • v =
        UniversalEnvelopingAlgebra.ι ℂ x • (UniversalEnvelopingAlgebra.ι ℂ y • v) -
        UniversalEnvelopingAlgebra.ι ℂ y • (UniversalEnvelopingAlgebra.ι ℂ x • v)
      rw [← mul_smul, ← mul_smul, ← sub_smul, iota_lie_eq, add_sub_cancel_left]
  let zElem : EnvAlg g :=
    ∑ f : Fin k → Fin N,
      LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.triDualVec (f s)))).prod) •
        ((List.finRange k).map (fun s =>
          UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod
  refine ⟨zElem, ?_⟩
  -- Telescoping commutator identity in any ring
  have htele : ∀ {R : Type u} [Ring R] (x : R) (u : Fin k → R),
      x * ((List.finRange k).map u).prod - ((List.finRange k).map u).prod * x =
      ∑ t : Fin k,
        ((List.finRange k).map (fun s => if s = t then x * u s - u s * x else u s)).prod := by
    intro R _ x u
    have haux : ∀ (l : List (Fin k)), l.Nodup →
        x * (l.map u).prod - (l.map u).prod * x =
        (l.map (fun t =>
          (l.map (fun s => if s = t then x * u s - u s * x else u s)).prod)).sum := by
      intro l hnd; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, List.sum_cons, if_true]
        have hsp : x * (u a * (l.map u).prod) - (u a * (l.map u).prod) * x =
            (x * u a - u a * x) * (l.map u).prod +
            u a * (x * (l.map u).prod - (l.map u).prod * x) := by noncomm_ring
        rw [hsp, ih hnd.2]
        congr 1
        · congr 1
          exact congrArg List.prod (List.map_congr_left fun s hs =>
            (if_neg (fun h1 : s = a => hnd.1 (h1 ▸ hs))).symm)
        · have hlms : ∀ (w : R) (xs : List R), w * xs.sum = (xs.map (w * ·)).sum := fun w xs => by
            induction xs with
            | nil => rw [List.map_nil, List.sum_nil, mul_zero]
            | cons v vs ihv => rw [List.map_cons, List.sum_cons, List.sum_cons, mul_add, ihv]
          rw [hlms, List.map_map]
          congr 1
          exact List.map_congr_left fun t ht => by
            have hat : a ≠ t := fun h1 => hnd.1 (h1 ▸ ht)
            simp [Function.comp, if_neg hat]
    rw [haux (List.finRange k) (List.nodup_finRange k), ← Fin.sum_univ_def]
  have hcomm_iota : ∀ x : g,
      UniversalEnvelopingAlgebra.ι ℂ x * zElem = zElem * UniversalEnvelopingAlgebra.ι ℂ x := by
    intro x
    rw [← sub_eq_zero]
    simp only [zElem, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have hstep1 := fun f : Fin k → Fin N =>
      htele (R := EnvAlg g) (UniversalEnvelopingAlgebra.ι ℂ x)
        (fun s => UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))
    simp_rw [hstep1]
    have hlie_u : ∀ b : Fin N,
        UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ (T.triBasis b) -
          UniversalEnvelopingAlgebra.ι ℂ (T.triBasis b) * UniversalEnvelopingAlgebra.ι ℂ x =
        ∑ c : Fin N,
          (-killingForm ℂ g ⁅x, T.triDualVec c⁆ (T.triBasis b)) •
            UniversalEnvelopingAlgebra.ι ℂ (T.triBasis c) := by
      intro b
      have h1 : UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ (T.triBasis b) -
          UniversalEnvelopingAlgebra.ι ℂ (T.triBasis b) * UniversalEnvelopingAlgebra.ι ℂ x =
          UniversalEnvelopingAlgebra.ι ℂ ⁅x, T.triBasis b⁆ := by
        rw [iota_lie_eq]; abel
      rw [h1]
      conv_lhs => rw [← T.triBasis.sum_repr ⁅x, T.triBasis b⁆]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      rw [T.repr_triBasis_eq_killing]
      have hinv := LieModule.traceForm_apply_lie_apply ℂ g g (T.triDualVec c) x (T.triBasis b)
      change killingForm ℂ g ⁅T.triDualVec c, x⁆ (T.triBasis b) =
        killingForm ℂ g (T.triDualVec c) ⁅x, T.triBasis b⁆ at hinv
      rw [← hinv, ← lie_skew x (T.triDualVec c), map_neg, LinearMap.neg_apply, neg_neg]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    -- Reindex and sum for each `t : Fin k`, then swap `t` back in to telescope inside `trace`!
    have hswap_t : ∀ t : Fin k,
        ∑ f : Fin k → Fin N,
          LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.triDualVec (f s)))).prod) •
            ((List.finRange k).map (fun s =>
              if s = t then
                UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)) -
                  UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)) * UniversalEnvelopingAlgebra.ι ℂ x
              else UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod =
        -(∑ g' : Fin k → Fin N,
          LinearMap.trace ℂ V (((List.finRange k).map (fun s =>
            if s = t then rho x * rho (T.triDualVec (g' s)) - rho (T.triDualVec (g' s)) * rho x
            else rho (T.triDualVec (g' s)))).prod) •
            ((List.finRange k).map (fun s =>
              UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (g' s)))).prod) := by
      intro t
      classical
      have hprod_expand : ∀ (f : Fin k → Fin N),
          ((List.finRange k).map (fun s =>
            if s = t then
              UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)) -
                UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)) * UniversalEnvelopingAlgebra.ι ℂ x
            else UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod =
          ∑ c : Fin N, (-killingForm ℂ g ⁅x, T.triDualVec c⁆ (T.triBasis (f t))) •
            ((List.finRange k).map (fun s =>
              UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (Function.update f t c s)))).prod := by
        intro f
        have hlin : ∀ (l : List (Fin k)), l.Nodup → t ∈ l →
            (l.map (fun s =>
              if s = t then
                ∑ c : Fin N, (-killingForm ℂ g ⁅x, T.triDualVec c⁆ (T.triBasis (f t))) •
                  UniversalEnvelopingAlgebra.ι ℂ (T.triBasis c)
              else UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod =
            ∑ c : Fin N, (-killingForm ℂ g ⁅x, T.triDualVec c⁆ (T.triBasis (f t))) •
              (l.map (fun s =>
                UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (Function.update f t c s)))).prod := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a l ih =>
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [List.map_cons, List.prod_cons, if_true, Finset.sum_mul,
                smul_mul_assoc, Function.update_self]
              refine Finset.sum_congr rfl fun c _ => ?_
              refine congrArg _ (congrArg _ (congrArg List.prod (List.map_congr_left fun s hs => ?_)))
              have hsa : s ≠ t := fun h1 => hnd.1 (h1 ▸ hs)
              simp [hsa]
            · have hat : a ≠ t := fun h1 => hnd.1 (h1 ▸ hm')
              simp only [List.map_cons, List.prod_cons, if_neg hat, ih hnd.2 hm',
                Finset.mul_sum, mul_smul_comm, Function.update_of_ne hat]
        have h1 := hlin (List.finRange k) (List.nodup_finRange k) (List.mem_finRange t)
        rw [← h1]
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        split_ifs with hst
        · subst hst; exact hlie_u (f s)
        · rfl
      have hrho_expand : ∀ (g' : Fin k → Fin N),
          ((List.finRange k).map (fun s =>
            if s = t then rho x * rho (T.triDualVec (g' s)) - rho (T.triDualVec (g' s)) * rho x
            else rho (T.triDualVec (g' s)))).prod =
          ∑ b : Fin N, killingForm ℂ g ⁅x, T.triDualVec (g' t)⁆ (T.triBasis b) •
            ((List.finRange k).map (fun s =>
              rho (T.triDualVec (Function.update g' t b s)))).prod := by
        intro g'
        have hsum_d : rho x * rho (T.triDualVec (g' t)) - rho (T.triDualVec (g' t)) * rho x =
            ∑ b : Fin N, killingForm ℂ g ⁅x, T.triDualVec (g' t)⁆ (T.triBasis b) •
              rho (T.triDualVec b) := by
          have hrl : rho x * rho (T.triDualVec (g' t)) - rho (T.triDualVec (g' t)) * rho x =
              rho ⁅x, T.triDualVec (g' t)⁆ := (hrho_lie x (T.triDualVec (g' t))).symm
          have hsk := (T.sum_killing_triDualVec ⁅x, T.triDualVec (g' t)⁆).symm
          exact hrl.trans ((congrArg rho hsk).trans (by rw [map_sum]; exact Finset.sum_congr rfl fun b _ => map_smul rho _ _))
        have hlin : ∀ (l : List (Fin k)), l.Nodup → t ∈ l →
            (l.map (fun s =>
              if s = t then
                ∑ b : Fin N, killingForm ℂ g ⁅x, T.triDualVec (g' t)⁆ (T.triBasis b) •
                  rho (T.triDualVec b)
              else rho (T.triDualVec (g' s)))).prod =
            ∑ b : Fin N, killingForm ℂ g ⁅x, T.triDualVec (g' t)⁆ (T.triBasis b) •
              (l.map (fun s => rho (T.triDualVec (Function.update g' t b s)))).prod := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a l ih =>
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [List.map_cons, List.prod_cons, if_true, Finset.sum_mul,
                smul_mul_assoc, Function.update_self]
              refine Finset.sum_congr rfl fun b _ => ?_
              refine congrArg _ (congrArg _ (congrArg List.prod (List.map_congr_left fun s hs => ?_)))
              have hsa : s ≠ t := fun h1 => hnd.1 (h1 ▸ hs)
              simp [hsa]
            · have hat : a ≠ t := fun h1 => hnd.1 (h1 ▸ hm')
              simp only [List.map_cons, List.prod_cons, if_neg hat, ih hnd.2 hm',
                Finset.mul_sum, mul_smul_comm, Function.update_of_ne hat]
        rw [← hlin (List.finRange k) (List.nodup_finRange k) (List.mem_finRange t)]
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        split_ifs with hst
        · subst hst; exact hsum_d
        · rfl
      simp_rw [hprod_expand, Finset.smul_sum, smul_smul, mul_neg, neg_smul,
        Finset.sum_neg_distrib, hrho_expand, map_sum, map_smul, Finset.sum_smul, smul_eq_mul]
      congr 1
      let swap : (Fin k → Fin N) × Fin N → (Fin k → Fin N) × Fin N :=
        fun p => (Function.update p.1 t p.2, p.1 t)
      have hswap_inv : ∀ p, swap (swap p) = p := fun ⟨f, c⟩ => by
        simp [swap]
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => swap p) (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ h12 => by simpa [hswap_inv] using congrArg swap h12)
        (fun p _ => ⟨swap p, Finset.mem_univ _, hswap_inv p⟩)
        (fun ⟨f, c⟩ _ => ?_)
      simp [swap, mul_comm]
    simp_rw [hswap_t, Finset.sum_neg_distrib]
    rw [neg_eq_zero, Finset.sum_comm]
    refine Finset.sum_eq_zero fun g' _ => ?_
    rw [← Finset.sum_smul, ← map_sum, ← htele (rho x), map_sub, LinearMap.trace_mul_comm,
      sub_self, zero_smul]
  change zElem ∈ Subalgebra.center ℂ (EnvAlg g)
  rw [Subalgebra.mem_center_iff]
  let C : Subalgebra ℂ (EnvAlg g) :=
    { carrier := {a | a * zElem = zElem * a}
      mul_mem' := fun {a b} ha hb => by
        change a * b * zElem = zElem * (a * b)
        have ha' : a * zElem = zElem * a := ha
        have hb' : b * zElem = zElem * b := hb
        rw [mul_assoc, hb', ← mul_assoc, ha', mul_assoc]
      one_mem' := by change 1 * zElem = zElem * 1; simp
      add_mem' := fun {a b} ha hb => by
        change (a + b) * zElem = zElem * (a + b)
        have ha' : a * zElem = zElem * a := ha
        have hb' : b * zElem = zElem * b := hb
        rw [add_mul, mul_add, ha', hb']
      algebraMap_mem' := fun c => Algebra.commutes c zElem }
  have htop : C = ⊤ := by
    rw [eq_top_iff, ← pbw_ad_gen (L := g), Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩; exact hcomm_iota x
  intro a; exact (htop.symm ▸ Algebra.mem_top : a ∈ C)

/-- Linear polynomial representing `λ ↦ ⟨λ, ν⟩_κ` in coordinates `q ↦ λ(H_q)`. -/
noncomputable def TriData.killingLinPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (nu : Module.Dual ℂ h) : MvPolynomial (Fin T.r) ℂ :=
  ∑ q : Fin T.r, MvPolynomial.C (T.bH.repr ((IsKilling.cartanEquivDual h).symm nu) q) *
    MvPolynomial.X q

lemma TriData.eval_killingLinPoly {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    (nu lam : Module.Dual ℂ h) :
    MvPolynomial.eval (fun q => lam (T.bH q)) (T.killingLinPoly nu) = dualKilling lam nu := by
  simp only [killingLinPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dualKilling]
  conv_rhs => rw [← T.bH.sum_repr ((IsKilling.cartanEquivDual h).symm nu)]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma TriData.isHomogeneous_killingLinPoly_pow {B : (IsKilling.rootSystem h).Base}
    (T : TriData g h B) (nu : Module.Dual ℂ h) (k : ℕ) :
    (T.killingLinPoly nu ^ k).IsHomogeneous k := by
  have h1 : (T.killingLinPoly nu).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ q)
  simpa using h1.pow k

/-- Top homogeneous degree-`k` part of `hcPoly (traceCenter V k)` equals
`∑_{ν ∈ S} (finrank V_ν) • killingLinPoly ν ^ k`. -/
lemma TriData.hcPoly_traceCenter_sub_degLe {B : (IsKilling.rootSystem h).Base}
    (T : TriData g h B) {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α})
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (EnvAlg g) V] [IsScalarTower ℂ (EnvAlg g) V]
    (S : Finset (Module.Dual ℂ h))
    (hS : (⨆ nu ∈ S, modWtSpace (g := g) (h := h) V nu) = ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    let topP : MvPolynomial (Fin T.r) ℂ :=
      ∑ nu ∈ S,
        (Module.finrank ℂ (modWtSpace (g := g) (h := h) V nu) : ℂ) •
          (T.killingLinPoly nu ^ k)
    polyDegLe (T.hcPoly hΨ (T.traceCenter V k).1 - topP) (k - 1) := by
  classical
  intro topP
  have htop_hom : topP.IsHomogeneous k :=
    by
      have haux : ∀ t : Finset (Module.Dual ℂ h),
          (∑ nu ∈ t, (Module.finrank ℂ (modWtSpace (g := g) (h := h) V nu) : ℂ) •
            T.killingLinPoly nu ^ k).IsHomogeneous k := by
        intro t; induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact MvPolynomial.isHomogeneous_zero _ _ _
        | insert nu t hnt ih =>
          rw [Finset.sum_insert hnt]; refine MvPolynomial.IsHomogeneous.add ?_ ih
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          simpa only [zero_add] using
            (MvPolynomial.isHomogeneous_C (Fin T.r)
              (Module.finrank ℂ (modWtSpace (g := g) (h := h) V nu) : ℂ)).mul
              (T.isHomogeneous_killingLinPoly_pow nu k)
      exact haux S
  refine polyDegLe_shift_sub _ k htop_hom ?_ hk
  let N := T.m + T.r + T.m
  let rho : g →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun x =>
        { toFun := fun v => UniversalEnvelopingAlgebra.ι ℂ x • v
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun c a => by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul (EnvAlg g) c, ← mul_smul, ← Algebra.commutes,
              mul_smul, algebraMap_smul] }
      map_add' := fun x y => LinearMap.ext fun v => by
        change UniversalEnvelopingAlgebra.ι ℂ (x + y) • v = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c x => LinearMap.ext fun v => by
        change UniversalEnvelopingAlgebra.ι ℂ (c • x) • v = _
        rw [map_smul, Algebra.smul_def, mul_smul, algebraMap_smul]; rfl }
  let allH : Finset (Fin k → Fin N) :=
    Finset.univ.filter (fun f => ∀ s : Fin k, f s ∈ Set.range T.idxH)
  let nonH : Finset (Fin k → Fin N) :=
    Finset.univ.filter (fun f => ¬ ∀ s : Fin k, f s ∈ Set.range T.idxH)
  have hpart : (Finset.univ : Finset (Fin k → Fin N)) = allH ∪ nonH := by
    ext f; simp only [allH, nonH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => em _, fun _ => trivial⟩
  have hdisj : Disjoint allH nonH := by
    rw [Finset.disjoint_left]; intro f h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let term : (Fin k → Fin N) → MvPolynomial (Fin T.r) ℂ := fun f =>
    LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.triDualVec (f s)))).prod) •
      T.uhToPoly (T.hcProj (((List.finRange k).map (fun s =>
        UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod))
  have hfull : T.uhToPoly (T.hcProj (T.traceCenter V k).1) =
      ∑ f ∈ allH, term f + ∑ f ∈ nonH, term f := by
    have htc : (T.traceCenter V k).1 = ∑ f : Fin k → Fin N,
        LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.triDualVec (f s)))).prod) •
          ((List.finRange k).map (fun s =>
            UniversalEnvelopingAlgebra.ι ℂ (T.triBasis (f s)))).prod := by
      delta TriData.traceCenter; rfl
    rw [htc]
    rw [map_sum, map_sum, hpart, Finset.sum_union hdisj]
    simp only [map_smul, term]
  have hnonH_deg : polyDegLe (∑ f ∈ nonH, term f) (k - 1) := by
    refine polyDegLe_sum _ _ fun f hf => ?_
    have hnot : ∃ s : Fin k, f s ∉ Set.range T.idxH := by
      have := (Finset.mem_filter.mp hf).2; push Not at this; exact this
    exact polyDegLe_smul _ (T.uhToPoly_hcProj_prod_nonH hk f hnot)
  suffices hallH_eq : ∑ f ∈ allH, term f = topP by
    rw [hfull, hallH_eq, add_sub_cancel_left]
    exact hnonH_deg
  have hallH_reindex : ∑ f ∈ allH, term f =
      ∑ q : Fin k → Fin T.r,
        LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.bH' (q s) : g))).prod) •
          ∏ s : Fin k, MvPolynomial.X (q s) := by
    have hinj : Function.Injective T.idxH := fun a b hab =>
      Fin.ext (by simpa [idxH] using congrArg Fin.val hab)
    have hdual_H : ∀ a : Fin T.r, T.triDualVec (T.idxH a) = (T.bH' a : g) := fun a => by
      have h1 : ¬ (T.m + a.1 < T.m) := by omega
      have h2 : T.m + a.1 < T.m + T.r := by omega
      simp [triDualVec, idxH, h1, h2]
    symm
    refine Finset.sum_bij (fun q _ s => T.idxH (q s))
      (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ⟨q s, rfl⟩⟩)
      (fun q₁ _ q₂ _ h12 => funext fun s => hinj (congrFun h12 s))
      (fun f hf => by
        have hall := (Finset.mem_filter.mp hf).2
        choose qf hqf using hall
        exact ⟨qf, Finset.mem_univ _, funext hqf⟩)
      (fun q _ => ?_)
    simp only [term, hdual_H, T.triBasis_apply, T.triVec_idxH]
    congr 1
    rw [T.uhToPoly_hcProj_prod_H (fun s => T.bH (q s))]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  rw [hallH_reindex]
  -- Both sides are polynomials in `Fin T.r`; prove equality by Zariski-dense evaluation on `ℂ^r`!
  have heval_eq : ∀ z : Fin T.r → ℂ,
      MvPolynomial.eval z
        (∑ q : Fin k → Fin T.r,
          LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.bH' (q s) : g))).prod) •
            ∏ s : Fin k, (MvPolynomial.X (q s) : MvPolynomial (Fin T.r) ℂ)) =
      MvPolynomial.eval z topP := by
    intro z
    let lam : Module.Dual ℂ h := T.bH.constr ℂ z
    have hlam : (fun q => lam (T.bH q)) = z := funext fun q => T.bH.constr_basis ℂ z q
    let tLam : h := (IsKilling.cartanEquivDual h).symm lam
    have htLam : ∑ a : Fin T.r, z a • (T.bH' a : g) = (tLam : g) := by
      have hkill : ∀ b : Fin T.r,
          killingForm ℂ g (∑ a : Fin T.r, z a • (T.bH' a : g) - (tLam : g)) (T.bH b : g) = 0 := by
        intro b
        have ht : killingForm ℂ g (tLam : g) (T.bH b : g) = z b := by
          change ((killingForm ℂ g).restrict h) tLam (T.bH b) = z b
          rw [LieAlgebra.restrict_killingForm]
          change IsKilling.cartanEquivDual h tLam (T.bH b) = z b
          simp [tLam, ← hlam]
        simp [map_sub, map_sum, map_smul, T.killing_bH'_bH, ht]
      have hh0 : (∑ a : Fin T.r, z a • T.bH' a) - tLam = 0 := by
        apply (IsKilling.cartanEquivDual h).injective
        rw [map_zero]; apply T.bH.ext; intro b
        change traceForm ℂ h g ((∑ a : Fin T.r, z a • T.bH' a) - tLam) (T.bH b) = 0
        rw [← LieAlgebra.restrict_killingForm]
        change killingForm ℂ g ((∑ a : Fin T.r, z a • T.bH' a - tLam : h) : g) (T.bH b : g) = 0
        rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum]
        exact hkill b
      have := congrArg (fun x : h => (x : g)) (sub_eq_zero.mp hh0)
      simpa [AddSubmonoidClass.coe_finsetSum] using this
    have hlhs : MvPolynomial.eval z
        (∑ q : Fin k → Fin T.r,
          LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.bH' (q s) : g))).prod) •
            ∏ s : Fin k, (MvPolynomial.X (q s) : MvPolynomial (Fin T.r) ℂ)) =
        LinearMap.trace ℂ V (rho (tLam : g) ^ k) := by
      simp only [map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      have hcomm_sum : ∑ q : Fin k → Fin T.r,
          LinearMap.trace ℂ V (((List.finRange k).map (fun s => rho (T.bH' (q s) : g))).prod) *
            ∏ s : Fin k, z (q s) =
          LinearMap.trace ℂ V (∑ q : Fin k → Fin T.r,
            (∏ s : Fin k, z (q s)) •
              ((List.finRange k).map (fun s => rho (T.bH' (q s) : g))).prod) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hcomm_sum]
      congr 1
      have hpow_exp : ∀ m : ℕ,
          ∑ q : Fin m → Fin T.r,
            (∏ s : Fin m, z (q s)) •
              ((List.finRange m).map (fun s => rho (T.bH' (q s) : g))).prod =
          (∑ a : Fin T.r, z a • rho (T.bH' a : g)) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← ih, Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
          let eqv : Fin T.r × (Fin m → Fin T.r) ≃ (Fin (m + 1) → Fin T.r) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun q => (q 0, Fin.tail q)
              left_inv := fun ⟨a, q⟩ => by simp
              right_inv := fun q => Fin.cons_self_tail q }
          rw [← Finset.sum_product']
          refine (Finset.sum_bij (fun p _ => eqv p) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h1 => eqv.injective h1)
            (fun q _ => ⟨eqv.symm q, Finset.mem_univ _, eqv.apply_symm_apply q⟩)
            (fun ⟨a, q⟩ _ => ?_)).symm
          have hfr : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ :=
            List.finRange_succ
          simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            hfr, List.map_cons, List.prod_cons, List.map_map]
          rfl
      rw [hpow_exp k]
      congr 1
      have hrh : rho (tLam : g) = ∑ a : Fin T.r, z a • rho (T.bH' a : g) := by
        rw [← htLam, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul rho (z a) _
      rw [hrh]
    -- Compute `trace ℂ V (rho tLam ^ k)` via a basis adapted to `V = ⨁_{ν ∈ S} V_ν`!
    have htrace : LinearMap.trace ℂ V (rho (tLam : g) ^ k) =
        ∑ nu ∈ S, (Module.finrank ℂ (modWtSpace (g := g) (h := h) V nu) : ℂ) *
          dualKilling lam nu ^ k := by
      let W : S → Submodule ℂ V := fun nu => modWtSpace (g := g) (h := h) V nu.1
      let bW : ∀ nu : S, Module.Basis (Fin (Module.finrank ℂ (W nu))) ℂ (W nu) :=
        fun nu => Module.finBasis ℂ (W nu)
      let Idx := Σ nu : S, Fin (Module.finrank ℂ (W nu))
      let vec : Idx → V := fun p => (bW p.1 p.2 : V)
      have hli : LinearIndependent ℂ vec := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hpart_sum : ∑ nu ∈ S.attach,
            (∑ i : Fin (Module.finrank ℂ (W nu)), c ⟨nu, i⟩ • (bW nu i : V)) = 0 := by
          simpa [Idx, vec, Fintype.sum_sigma] using hc
        have hsumS : ∑ nu ∈ S,
            (if hnu : nu ∈ S then
              ∑ i : Fin (Module.finrank ℂ (W ⟨nu, hnu⟩)), c ⟨⟨nu, hnu⟩, i⟩ • (bW ⟨nu, hnu⟩ i : V)
            else 0) = 0 := by
          rw [← Finset.sum_attach (s := S)]
          convert hpart_sum using 2 with nu _
          exact dif_pos nu.2
        have hall : ∀ nu ∈ S,
            (if hnu : nu ∈ S then
              ∑ i : Fin (Module.finrank ℂ (W ⟨nu, hnu⟩)), c ⟨⟨nu, hnu⟩, i⟩ • (bW ⟨nu, hnu⟩ i : V)
            else 0) = 0 := by
          let gTerm : Module.Dual ℂ h → V := fun nu =>
            if hnu : nu ∈ S then
              ∑ i : Fin (Module.finrank ℂ (W ⟨nu, hnu⟩)), c ⟨⟨nu, hnu⟩, i⟩ • (bW ⟨nu, hnu⟩ i : V)
            else 0
          have hg_mem : ∀ nu ∈ S, gTerm nu ∈ modWtSpace (g := g) (h := h) V nu := fun nu hnu => by
            simp only [gTerm, dif_pos hnu]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bW ⟨nu, hnu⟩ i).2
          exact mem_of_sum_modWtSpace (g := g) (h := h) (⊥ : Submodule (EnvAlg g) V)
            S gTerm hg_mem (by simpa [gTerm] using hsumS)
        rintro ⟨⟨nu, hnu⟩, i⟩
        have h0 := hall nu hnu
        rw [dif_pos hnu] at h0
        have hsub0 : ∑ j : Fin (Module.finrank ℂ (W ⟨nu, hnu⟩)),
            c ⟨⟨nu, hnu⟩, j⟩ • bW ⟨nu, hnu⟩ j = 0 :=
          Subtype.ext (by simpa [AddSubmonoidClass.coe_finsetSum] using h0)
        exact Fintype.linearIndependent_iff.mp (bW ⟨nu, hnu⟩).linearIndependent _ hsub0 i
      have hsp : ⊤ ≤ Submodule.span ℂ (Set.range vec) := by
        rw [← hS]
        refine iSup₂_le fun nu hnu v hv => ?_
        have hrepr := (bW ⟨nu, hnu⟩).sum_repr ⟨v, hv⟩
        have hv' : v = ∑ i : Fin (Module.finrank ℂ (W ⟨nu, hnu⟩)),
            (bW ⟨nu, hnu⟩).repr ⟨v, hv⟩ i • vec ⟨⟨nu, hnu⟩, i⟩ := by
          have := congrArg Subtype.val hrepr.symm
          rw [AddSubmonoidClass.coe_finsetSum] at this
          exact this
        rw [hv']
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨nu, hnu⟩, i⟩, rfl⟩)
      let bTot : Module.Basis Idx ℂ V := Module.Basis.mk hli hsp
      have heig : ∀ p : Idx, (rho (tLam : g) ^ k) (bTot p) =
          dualKilling lam p.1.1 ^ k • bTot p := by
        intro p
        have h1 : ∀ v ∈ W p.1, rho (tLam : g) v = dualKilling lam p.1.1 • v := fun v hv => by
          have := hv tLam
          have h2 : dualKilling p.1.1 lam = p.1.1 tLam := by
            simp only [dualKilling, tLam]
          change UniversalEnvelopingAlgebra.ι ℂ (tLam : g) • v = _
          rw [this, ← h2, dualKilling_comm]
        have h2 : ∀ n : ℕ, (rho (tLam : g) ^ n) (vec p) = dualKilling lam p.1.1 ^ n • vec p := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1 (vec p) (bW p.1 p.2).2,
              smul_smul, mul_comm, pow_succ']
        have hb : bTot p = vec p := Module.Basis.mk_apply _ _ p
        rw [hb, h2 k]
      rw [LinearMap.trace_eq_matrix_trace ℂ bTot, Matrix.trace]
      have hdiag : ∀ p : Idx,
          (LinearMap.toMatrix bTot bTot (rho (tLam : g) ^ k)) p p = dualKilling lam p.1.1 ^ k := by
        intro p
        simp only [LinearMap.toMatrix_apply, heig, map_smul, Module.Basis.repr_self,
          Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
      simp only [Matrix.diag, hdiag]
      change ∑ p : (a : ↥S) × Fin (Module.finrank ℂ (W a)), dualKilling lam p.1.1 ^ k = _
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, W]
      exact Finset.sum_attach S fun nu =>
        (Module.finrank ℂ (modWtSpace (g := g) (h := h) V nu) : ℂ) * dualKilling lam nu ^ k
    rw [hlhs, htrace]
    simp only [topP, ← hlam, map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C, map_pow, T.eval_killingLinPoly]
  -- Deduce polynomial equality from `heval_eq` via `mvPoly_eq_zero_of_nat_pos` (or case `r = 0`)
  rw [← sub_eq_zero]
  by_cases hr0 : T.r = 0
  · set D := _ - topP
    have hC : D = MvPolynomial.C (D.coeff 0) := by
      conv_lhs => rw [D.as_sum]
      have hsub : D.support ⊆ {0} := by
        intro m _; rw [Finset.mem_singleton]; ext q; exact Fin.elim0 (hr0 ▸ q)
      rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]),
        Finset.sum_singleton, MvPolynomial.monomial_zero']
    have h0 : MvPolynomial.eval 0 D = 0 := by rw [map_sub, heval_eq 0, sub_self]
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]
  · refine mvPoly_eq_zero_of_nat_pos ⟨0, Nat.pos_of_ne_zero hr0⟩ _ fun z _ => ?_
    rw [map_sub, heval_eq z, sub_self]

/-- Forward-difference identity `∑_{e=0}^d (-1)^{d-e} C(d, e) e^a = 0` (`a < d`) and `d!` (`a = d`). -/
lemma fwdDiff_pow (d a : ℕ) (ha : a ≤ d) :
    ∑ e ∈ Finset.range (d + 1),
      (-1 : ℂ) ^ (d - e) * (d.choose e : ℂ) * (e : ℂ) ^ a =
    if a = d then (d.factorial : ℂ) else 0 := by
  induction d generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst ha0; simp
  | succ d ih =>
    by_cases ha0 : a = 0
    · subst ha0
      simp only [pow_zero, mul_one, show ¬ (0 = d + 1) by omega, if_false]
      have h0 : ((1 : ℂ) + (-1 : ℂ)) ^ (d + 1) = 0 := by simp
      rw [add_pow] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun e _ => by ring
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      rw [Finset.sum_range_succ' _ (d + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        zero_pow (Nat.succ_ne_zero a'), mul_zero, add_zero]
      have hterm : ∀ e ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (d + 1 - (e + 1)) * ((d + 1).choose (e + 1) : ℂ) *
            ((e + 1 : ℕ) : ℂ) ^ (a' + 1) =
          ((d + 1 : ℕ) : ℂ) *
            ((-1 : ℂ) ^ (d - e) * (d.choose e : ℂ) * ((e + 1 : ℕ) : ℂ) ^ a') := by
        intro e _
        have hch : ((d + 1 : ℕ) : ℂ) * (d.choose e : ℂ) =
            ((d + 1).choose (e + 1) : ℂ) * ((e + 1 : ℕ) : ℂ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq d e)
        rw [Nat.succ_sub_succ, pow_succ ((e + 1 : ℕ) : ℂ) a']
        calc (-1 : ℂ) ^ (d - e) * ((d + 1).choose (e + 1) : ℂ) *
              (((e + 1 : ℕ) : ℂ) ^ a' * ((e + 1 : ℕ) : ℂ))
            = (-1 : ℂ) ^ (d - e) * (((d + 1).choose (e + 1) : ℂ) * ((e + 1 : ℕ) : ℂ)) *
              ((e + 1 : ℕ) : ℂ) ^ a' := by ring
          _ = (-1 : ℂ) ^ (d - e) * (((d + 1 : ℕ) : ℂ) * (d.choose e : ℂ)) *
              ((e + 1 : ℕ) : ℂ) ^ a' := by rw [← hch]
          _ = _ := by ring
      have hterm' : ∀ e ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (d + 1 - (e + 1)) * ((d + 1).choose (e + 1) : ℂ) *
            ((e + 1 : ℕ) : ℂ) ^ (a' + 1) =
          ((d + 1 : ℕ) : ℂ) * ∑ b ∈ Finset.range (a' + 1),
            (a'.choose b : ℂ) * ((-1 : ℂ) ^ (d - e) * (d.choose e : ℂ) * (e : ℂ) ^ b) := by
        intro e he
        rw [hterm e he]
        congr 1
        have hbin : ((e + 1 : ℕ) : ℂ) ^ a' =
            ∑ b ∈ Finset.range (a' + 1), (a'.choose b : ℂ) * (e : ℂ) ^ b := by
          rw [Nat.cast_add, Nat.cast_one, add_pow]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hbin, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ b ∈ Finset.range (a' + 1),
          ∑ e ∈ Finset.range (d + 1),
            (a'.choose b : ℂ) * ((-1 : ℂ) ^ (d - e) * (d.choose e : ℂ) * (e : ℂ) ^ b) =
          (a'.choose b : ℂ) * (if b = d then (d.factorial : ℂ) else 0) := by
        intro b hb
        rw [← Finset.mul_sum, ih b (by have := Finset.mem_range.mp hb; omega)]
      rw [Finset.sum_congr rfl hinner]
      by_cases had : a' = d
      · subst had
        simp [Nat.factorial_succ]
      · have hne : a' + 1 ≠ d + 1 := by omega
        rw [if_neg hne]
        have h0 : ∑ b ∈ Finset.range (a' + 1),
            (a'.choose b : ℂ) * (if b = d then (d.factorial : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hbd : b ≠ d := by have := Finset.mem_range.mp hb; omega
            simp [hbd]
        rw [h0, mul_zero]

/-- Polarization over `ℕ`: every homogeneous degree-`k` polynomial generated by a linear family
`L_0, ..., L_{r-1}` lies in the `ℂ`-span of `{(∑ q, c q • L_q)^k | c : Fin r → ℕ}`. -/
private lemma multiPow_finset {r : ℕ} :
    ∀ (s : Finset (Fin r)) (n : ℕ) (f : Fin r → MvPolynomial (Fin r) ℂ),
      (∑ q ∈ s, f q) ^ n =
        ∑ a ∈ (Fintype.piFinset fun q => if q ∈ s then Finset.range (n + 1) else {0}).filter
            (fun a => ∑ q ∈ s, a q = n),
          ((n.factorial : ℂ) * ∏ q ∈ s, ((a q).factorial : ℂ)⁻¹) •
            ∏ q ∈ s, f q ^ a q := by
  classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro n f
      by_cases hn0 : n = 0
      · subst hn0
        have hfilt : (Fintype.piFinset fun _ : Fin r => ({0} : Finset ℕ)).filter
            (fun _ => (0 : ℕ) = 0) = {0} := by
          ext a; simp [funext_iff]
        have hf' : (Fintype.piFinset fun q : Fin r =>
            if q ∈ (∅ : Finset (Fin r)) then Finset.range (0 + 1) else ({0} : Finset ℕ)).filter
            (fun a => ∑ q ∈ (∅ : Finset (Fin r)), a q = 0) = {0} := by
          ext a; simp [funext_iff]
        rw [hf', Finset.sum_singleton]; simp
      · simp [zero_pow hn0, Ne.symm hn0]
    | insert q₀ s hq₀ ih =>
      intro n f
      rw [Finset.sum_insert hq₀, add_pow]
      let inner : ℕ → Finset (Fin r → ℕ) := fun e =>
        (Fintype.piFinset fun q => if q ∈ s then Finset.range (n - e + 1) else {0}).filter
          (fun a => ∑ q ∈ s, a q = n - e)
      let target : Finset (Fin r → ℕ) :=
        (Fintype.piFinset fun q => if q ∈ insert q₀ s then Finset.range (n + 1) else {0}).filter
          (fun a => ∑ q ∈ insert q₀ s, a q = n)
      let gTerm : ℕ → (Fin r → ℕ) → MvPolynomial (Fin r) ℂ := fun e a =>
        f q₀ ^ e * ((((n - e).factorial : ℂ) * ∏ q ∈ s, ((a q).factorial : ℂ)⁻¹) •
          ∏ q ∈ s, f q ^ a q) * (n.choose e : MvPolynomial (Fin r) ℂ)
      let tTerm : (Fin r → ℕ) → MvPolynomial (Fin r) ℂ := fun b =>
        ((n.factorial : ℂ) * ∏ q ∈ insert q₀ s, ((b q).factorial : ℂ)⁻¹) •
          ∏ q ∈ insert q₀ s, f q ^ b q
      have hstep_s : ∑ e ∈ Finset.range (n + 1),
          f q₀ ^ e * (∑ q ∈ s, f q) ^ (n - e) * (n.choose e : MvPolynomial (Fin r) ℂ) =
          ∑ p ∈ (Finset.range (n + 1)).sigma inner, gTerm p.1 p.2 := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun e _ => by
          rw [ih (n - e) f, Finset.mul_sum, Finset.sum_mul]
      rw [hstep_s]
      show ∑ p ∈ (Finset.range (n + 1)).sigma inner, gTerm p.1 p.2 = ∑ b ∈ target, tTerm b
      refine Finset.sum_bij (fun p _ => Function.update p.2 q₀ p.1)
        (fun p hp => by
          rcases Finset.mem_sigma.mp hp with ⟨he, ha⟩
          rcases Finset.mem_filter.mp ha with ⟨hapi, hasum⟩
          have hen : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => ?_, ?_⟩
          · by_cases hqq : q = q₀
            · subst hqq; simp [he]
            · have hq := Fintype.mem_piFinset.mp hapi q
              simp only [Function.update_of_ne hqq, Finset.mem_insert, hqq, false_or]
              by_cases hqs : q ∈ s
              · simp only [if_pos hqs, Finset.mem_range] at hq ⊢; omega
              · simpa [if_neg hqs] using hq
          · rw [Finset.sum_insert hq₀, Function.update_self]
            have hseq : ∑ q ∈ s, Function.update p.2 q₀ p.1 q = ∑ q ∈ s, p.2 q :=
              Finset.sum_congr rfl fun q hqs =>
                Function.update_of_ne (fun h1 : q = q₀ => hq₀ (h1 ▸ hqs)) _ _
            rw [hseq, hasum]; omega)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have he : p₁.1 = p₂.1 := by
            have := congrFun heq q₀; simpa only [Function.update_self] using this
          have ha1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
          have ha2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
          have ha : p₁.2 = p₂.2 := funext fun q => by
            by_cases hqq : q = q₀
            · subst hqq
              have h1 : p₁.2 q = 0 := by simpa [hq₀] using ha1 q
              have h2 : p₂.2 q = 0 := by simpa [hq₀] using ha2 q
              rw [h1, h2]
            · have := congrFun heq q
              simpa only [Function.update_of_ne hqq] using this
          exact Sigma.ext he (heq_of_eq ha))
        (fun b hb => by
          rcases Finset.mem_filter.mp hb with ⟨hbpi, hbsum⟩
          rw [Finset.sum_insert hq₀] at hbsum
          have hbn : b q₀ ≤ n := by omega
          refine ⟨⟨b q₀, Function.update b q₀ 0⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbn),
             Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => ?_, ?_⟩⟩, ?_⟩
          · by_cases hqq : q = q₀
            · subst hqq; simp [hq₀]
            · simp only [Function.update_of_ne hqq]
              by_cases hqs : q ∈ s
              · simp only [if_pos hqs, Finset.mem_range]
                have hle : b q ≤ ∑ x ∈ s, b x :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqs
                omega
              · have hq := Fintype.mem_piFinset.mp hbpi q
                simpa [Finset.mem_insert, hqq, hqs] using hq
          · have hseq : ∑ q ∈ s, Function.update b q₀ 0 q = ∑ q ∈ s, b q :=
              Finset.sum_congr rfl fun q hqs =>
                Function.update_of_ne (fun h1 : q = q₀ => hq₀ (h1 ▸ hqs)) _ _
            change ∑ q ∈ s, Function.update b q₀ 0 q = n - b q₀
            rw [hseq]; omega
          · ext q; by_cases hqq : q = q₀ <;> simp [hqq])
        (fun p hp => by
          have hen : p.1 ≤ n :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
          have hpeq : ∏ q ∈ insert q₀ s, f q ^ Function.update p.2 q₀ p.1 q =
              f q₀ ^ p.1 * ∏ q ∈ s, f q ^ p.2 q := by
            rw [Finset.prod_insert hq₀, Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun q hqs => by
              rw [Function.update_of_ne (fun h1 : q = q₀ => hq₀ (h1 ▸ hqs))]
          have hfeq : ∏ q ∈ insert q₀ s, ((Function.update p.2 q₀ p.1 q).factorial : ℂ)⁻¹ =
              (p.1.factorial : ℂ)⁻¹ * ∏ q ∈ s, ((p.2 q).factorial : ℂ)⁻¹ := by
            rw [Finset.prod_insert hq₀, Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun q hqs => by
              rw [Function.update_of_ne (fun h1 : q = q₀ => hq₀ (h1 ▸ hqs))]
          have hch : (n.choose p.1 : ℂ) * ((n - p.1).factorial : ℂ) =
              (n.factorial : ℂ) * (p.1.factorial : ℂ)⁻¹ := by
            have hpf : (p.1.factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
            rw [eq_mul_inv_iff_mul_eq₀ hpf]
            have hnat := Nat.choose_mul_factorial_mul_factorial hen
            have hcast : (n.choose p.1 : ℂ) * (p.1.factorial : ℂ) * ((n - p.1).factorial : ℂ) =
                (n.factorial : ℂ) := by exact_mod_cast hnat
            linear_combination hcast
          have hcn : (n.choose p.1 : MvPolynomial (Fin r) ℂ) =
              algebraMap ℂ (MvPolynomial (Fin r) ℂ) (n.choose p.1 : ℂ) := by simp
          show gTerm p.1 p.2 = tTerm (Function.update p.2 q₀ p.1)
          dsimp only [gTerm, tTerm]
          rw [hpeq, hfeq, hcn, mul_smul_comm, ← Algebra.commutes, ← mul_assoc,
            Algebra.smul_def, ← mul_assoc, ← map_mul]
          rw [Algebra.smul_def]
          congr 1; congr 1
          calc (n.choose p.1 : ℂ) * (((n - p.1).factorial : ℂ) *
                  ∏ q ∈ s, ((p.2 q).factorial : ℂ)⁻¹)
              = ((n.choose p.1 : ℂ) * ((n - p.1).factorial : ℂ)) *
                  ∏ q ∈ s, ((p.2 q).factorial : ℂ)⁻¹ := by ring
            _ = ((n.factorial : ℂ) * (p.1.factorial : ℂ)⁻¹) *
                  ∏ q ∈ s, ((p.2 q).factorial : ℂ)⁻¹ := by rw [hch]
            _ = _ := by ring)

lemma monomial_mem_span_nat_pow {r : ℕ} (L : Fin r → MvPolynomial (Fin r) ℂ)
    (d : Fin r →₀ ℕ) :
    (∏ q : Fin r, L q ^ d q) ∈
      Submodule.span ℂ
        {P : MvPolynomial (Fin r) ℂ |
          ∃ c : Fin r → ℕ, P = (∑ q : Fin r, (c q : ℂ) • L q) ^ mdeg d} := by
  classical
  let k := mdeg d
  have hk : ∑ q : Fin r, d q = k := by simp [k, mdeg, Finsupp.sum_fintype]
  let box : Finset (Fin r → ℕ) := Fintype.piFinset fun q => Finset.range (d q + 1)
  let polSum : MvPolynomial (Fin r) ℂ :=
    ∑ c ∈ box,
      (∏ q : Fin r, (-1 : ℂ) ^ (d q - c q) * ((d q).choose (c q) : ℂ)) •
        (∑ q : Fin r, (c q : ℂ) • L q) ^ k
  have hpol_eq : polSum = (k.factorial : ℂ) • ∏ q : Fin r, L q ^ d q := by
    let idxK := (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).filter
      (fun a : Fin r → ℕ => ∑ q : Fin r, a q = k)
    have hexp : ∀ c ∈ box,
        (∑ q : Fin r, (c q : ℂ) • L q) ^ k =
        ∑ a ∈ idxK,
          ((k.factorial : ℂ) * (∏ q : Fin r, ((a q).factorial : ℂ)⁻¹) *
            (∏ q : Fin r, (c q : ℂ) ^ a q)) • ∏ q : Fin r, L q ^ a q := by
      intro c _
      have h1 := multiPow_finset Finset.univ k (fun q => (c q : ℂ) • L q)
      simp only [Finset.mem_univ, if_true] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpr : ∏ q : Fin r, ((c q : ℂ) • L q) ^ a q =
          (∏ q : Fin r, (c q : ℂ) ^ a q) • ∏ q : Fin r, L q ^ a q := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_pow,
          Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [hpr, smul_smul]
    simp only [polSum]
    rw [Finset.sum_congr rfl fun c hc => by rw [hexp c hc, Finset.smul_sum]]
    rw [Finset.sum_comm]
    have hcoeff : ∀ a ∈ idxK,
        ∑ c ∈ box,
          (∏ q : Fin r, (-1 : ℂ) ^ (d q - c q) * ((d q).choose (c q) : ℂ)) •
            (((k.factorial : ℂ) * (∏ q : Fin r, ((a q).factorial : ℂ)⁻¹) *
              (∏ q : Fin r, (c q : ℂ) ^ a q)) • ∏ q : Fin r, L q ^ a q) =
        if a = (fun q => d q) then (k.factorial : ℂ) • ∏ q : Fin r, L q ^ d q else 0 := by
      intro a ha
      have hasum : ∑ q : Fin r, a q = k := (Finset.mem_filter.mp ha).2
      simp_rw [smul_smul]
      rw [← Finset.sum_smul]
      have hfac_out : ∑ c ∈ box,
          (∏ q : Fin r, (-1 : ℂ) ^ (d q - c q) * ((d q).choose (c q) : ℂ)) *
            ((k.factorial : ℂ) * (∏ q : Fin r, ((a q).factorial : ℂ)⁻¹) *
              (∏ q : Fin r, (c q : ℂ) ^ a q)) =
          ((k.factorial : ℂ) * (∏ q : Fin r, ((a q).factorial : ℂ)⁻¹)) *
            ∏ q : Fin r, ∑ e ∈ Finset.range (d q + 1),
              (-1 : ℂ) ^ (d q - e) * ((d q).choose e : ℂ) * (e : ℂ) ^ a q := by
        conv_rhs => rw [Finset.prod_univ_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpm : (∏ q : Fin r, (-1 : ℂ) ^ (d q - c q) * ((d q).choose (c q) : ℂ)) *
            (∏ q : Fin r, (c q : ℂ) ^ a q) =
            ∏ q : Fin r, ((-1 : ℂ) ^ (d q - c q) * ((d q).choose (c q) : ℂ) * (c q : ℂ) ^ a q) := by
          rw [← Finset.prod_mul_distrib]
        rw [← hpm]; ring
      rw [hfac_out]
      by_cases had : a = fun q => d q
      · rw [if_pos had, had]
        have hprod_d : ∏ q : Fin r, ∑ e ∈ Finset.range (d q + 1),
            (-1 : ℂ) ^ (d q - e) * ((d q).choose e : ℂ) * (e : ℂ) ^ d q =
            ∏ q : Fin r, ((d q).factorial : ℂ) :=
          Finset.prod_congr rfl fun q _ => by rw [fwdDiff_pow (d q) (d q) le_rfl, if_pos rfl]
        rw [hprod_d, mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : ∏ q : Fin r, (((d q).factorial : ℂ)⁻¹ * ((d q).factorial : ℂ)) = 1 :=
          Finset.prod_eq_one fun q _ =>
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [h1, mul_one]
      · rw [if_neg had]
        have hex_lt : ∃ q : Fin r, a q < d q := by
          by_contra! hge
          have hne : ∃ q : Fin r, d q < a q := by
            by_contra! hle
            exact had (funext fun q => le_antisymm (hle q) (hge q))
          rcases hne with ⟨q₀, hq₀⟩
          have hlt : ∑ q : Fin r, d q < ∑ q : Fin r, a q :=
            Finset.sum_lt_sum (fun q _ => hge q) ⟨q₀, Finset.mem_univ q₀, hq₀⟩
          omega
        rcases hex_lt with ⟨q₀, hq₀⟩
        have h0 : ∏ q : Fin r, ∑ e ∈ Finset.range (d q + 1),
            (-1 : ℂ) ^ (d q - e) * ((d q).choose e : ℂ) * (e : ℂ) ^ a q = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ q₀)
            (by rw [fwdDiff_pow (d q₀) (a q₀) hq₀.le, if_neg (ne_of_lt hq₀)])
        rw [h0, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl hcoeff]
    have hd_mem : (fun q => d q) ∈ idxK :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => Finset.mem_range.mpr (by
        have : d q ≤ ∑ q' : Fin r, d q' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
        omega), hk⟩
    simp [hd_mem]
  have hpol_mem : polSum ∈ Submodule.span ℂ
      {P : MvPolynomial (Fin r) ℂ |
        ∃ c : Fin r → ℕ, P = (∑ q : Fin r, (c q : ℂ) • L q) ^ k} :=
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsc := Submodule.smul_mem _ (k.factorial : ℂ)⁻¹ hpol_mem
  rwa [hpol_eq, smul_smul, inv_mul_cancel₀ hkf, one_smul] at hsc

/-- Harish-Chandra surjectivity: every Weyl-invariant polynomial on `h*` is the Harish-Chandra
polynomial of some central element `D ∈ Z(U(g))`. -/
lemma TriData.harishChandra_surj {B : (IsKilling.rootSystem h).Base} (T : TriData g h B)
    {Ψ : Set h.root} (hΨ : Ψ = {α | B.IsPos α}) :
    ∀ P : MvPolynomial (Fin T.r) ℂ,
      (∀ (w : weylGroup B) (lam : Module.Dual ℂ h),
        MvPolynomial.eval (fun q => w.1 lam (T.bH q)) P =
          MvPolynomial.eval (fun q => lam (T.bH q)) P) →
      ∃ D : EnvCenter g, T.hcPoly hΨ D.1 = P := by
  classical
  have _ : Finite (weylGroup B) := weylGroup_finite B
  let _ : Fintype (weylGroup B) := Fintype.ofFinite (weylGroup B)
  -- Action of `w : W` on `MvPolynomial (Fin T.r) ℂ` preserving homogeneous degree
  let wAct : weylGroup B → MvPolynomial (Fin T.r) ℂ →ₐ[ℂ] MvPolynomial (Fin T.r) ℂ := fun w =>
    MvPolynomial.aeval fun q : Fin T.r =>
      ∑ a : Fin T.r,
        MvPolynomial.C (w.1 (fundWt B (T.simpIdx a)) (T.bH q)) * MvPolynomial.X a
  have hwAct_eval : ∀ (w : weylGroup B) (P : MvPolynomial (Fin T.r) ℂ) (lam : Module.Dual ℂ h),
      MvPolynomial.eval (fun q => lam (T.bH q)) (wAct w P) =
        MvPolynomial.eval (fun q => w.1 lam (T.bH q)) P := by
    intro w P lam
    have hcomp : (MvPolynomial.aeval (fun q => lam (T.bH q))).comp (wAct w) =
        MvPolynomial.aeval (fun q => w.1 lam (T.bH q)) := by
      apply MvPolynomial.algHom_ext
      intro q
      simp only [AlgHom.comp_apply, wAct, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      have hlam_exp : w.1 lam =
          ∑ a : Fin T.r, lam (T.bH a) • w.1 (fundWt B (T.simpIdx a)) := by
        conv_lhs => rw [dual_eq_sum_fundWt B lam]
        rw [map_sum, ← T.simpIdx.sum_comp (fun i => w.1 (lam (IsKilling.coroot i.1.1) • fundWt B i))]
        exact Finset.sum_congr rfl fun a _ => by rw [map_smul, T.bH_apply]
      conv_rhs => rw [hlam_exp]
      simp [mul_comm]
    exact AlgHom.congr_fun hcomp P
  have hpoly_eq_of_eval : ∀ P₁ P₂ : MvPolynomial (Fin T.r) ℂ,
      (∀ lam : Module.Dual ℂ h,
        MvPolynomial.eval (fun q => lam (T.bH q)) P₁ =
          MvPolynomial.eval (fun q => lam (T.bH q)) P₂) → P₁ = P₂ := by
    intro P₁ P₂ heq
    rw [← sub_eq_zero]
    have hz : ∀ z : Fin T.r → ℂ, MvPolynomial.eval z (P₁ - P₂) = 0 := by
      intro z
      let lam : Module.Dual ℂ h := T.bH.constr ℂ z
      have hlam : (fun q => lam (T.bH q)) = z := funext fun q => T.bH.constr_basis ℂ z q
      rw [← hlam, map_sub, heq lam, sub_self]
    by_cases hr0 : T.r = 0
    · set D := P₁ - P₂
      have hC : D = MvPolynomial.C (D.coeff 0) := by
        conv_lhs => rw [D.as_sum]
        have hsub : D.support ⊆ {0} := by
          intro m _; rw [Finset.mem_singleton]; ext q; exact Fin.elim0 (hr0 ▸ q)
        rw [Finset.sum_subset hsub (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]),
          Finset.sum_singleton, MvPolynomial.monomial_zero']
      have h0 := hz 0; rw [hC, MvPolynomial.eval_C] at h0; rw [hC, h0, map_zero]
    · exact mvPoly_eq_zero_of_nat_pos ⟨0, Nat.pos_of_ne_zero hr0⟩ _ fun z _ => hz z
  have hwAct_hom : ∀ (w : weylGroup B) {k : ℕ} {Q : MvPolynomial (Fin T.r) ℂ},
      Q.IsHomogeneous k → (wAct w Q).IsHomogeneous k := by
    intro w k Q hQ
    have h1 : ∀ q : Fin T.r, (wAct w (MvPolynomial.X q)).IsHomogeneous 1 := fun q => by
      simp only [wAct, MvPolynomial.aeval_X]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ a)
    rw [Q.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hm_deg : ∑ q ∈ m.support, m q = k := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hprod : (∏ q ∈ m.support, wAct w (MvPolynomial.X q ^ m q)).IsHomogeneous
        (∑ q ∈ m.support, m q) := by
      clear hm_deg hm
      induction m.support using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin T.r) ℂ
      | insert q s hqs ih =>
        rw [Finset.prod_insert hqs, Finset.sum_insert hqs, map_pow]
        simpa using ((h1 q).pow (m q)).mul ih
    rw [hm_deg] at hprod
    simpa [wAct] using (MvPolynomial.isHomogeneous_C (Fin T.r) (Q.coeff m)).mul hprod
  have hwAct_killing : ∀ (w : weylGroup B) (nu : Module.Dual ℂ h) (k : ℕ),
      wAct w (T.killingLinPoly nu ^ k) = T.killingLinPoly (w⁻¹.1 nu) ^ k := by
    intro w nu k
    apply hpoly_eq_of_eval; intro lam
    rw [hwAct_eval, map_pow, map_pow, T.eval_killingLinPoly, T.eval_killingLinPoly]
    have h1 := dualKilling_weylGroup B w⁻¹ (w.1 lam) nu
    have h2 : w⁻¹.1 (w.1 lam) = lam := w.1.symm_apply_apply lam
    rw [h2] at h1; rw [h1]
  -- Express each `X q` as a linear combination of `L a := killingLinPoly (fundWt (simpIdx a))`!
  let Lf : Fin T.r → MvPolynomial (Fin T.r) ℂ := fun a =>
    T.killingLinPoly (fundWt B (T.simpIdx a))
  have hX_in_Lf : ∀ q : Fin T.r,
      ∃ coef : Fin T.r → ℂ,
        (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) = ∑ a : Fin T.r, coef a • Lf a := by
    intro q
    let tH : Module.Dual ℂ h := IsKilling.cartanEquivDual h (T.bH q)
    refine ⟨fun a => tH (IsKilling.coroot (T.simpIdx a).1.1), ?_⟩
    apply hpoly_eq_of_eval; intro lam
    simp only [MvPolynomial.eval_X, map_sum, Algebra.smul_def, map_mul,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, Lf, T.eval_killingLinPoly]
    have htH : tH = ∑ a : Fin T.r,
        tH (IsKilling.coroot (T.simpIdx a).1.1) • fundWt B (T.simpIdx a) := by
      conv_lhs => rw [dual_eq_sum_fundWt B tH]
      exact (T.simpIdx.sum_comp
        (fun i => tH (IsKilling.coroot i.1.1) • fundWt B i)).symm
    have hdk : dualKilling lam tH = lam (T.bH q) := by
      simp [dualKilling, tH]
    conv_lhs => rw [← hdk, htH]
    rw [dualKilling_sum_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dualKilling_smul_right, ← T.bH_apply]
  -- Every homogeneous degree-`k` (`k ≥ 1`) polynomial lies in `span { killingLinPoly μ ^ k | μ ∈ Λ⁺ }`
  have hhom_span_dom : ∀ {k : ℕ} (hk : 1 ≤ k) {Q : MvPolynomial (Fin T.r) ℂ},
      Q.IsHomogeneous k →
      Q ∈ Submodule.span ℂ
        {R : MvPolynomial (Fin T.r) ℂ |
          ∃ mu : Module.Dual ℂ h, IsDominantIntegral g h Ψ mu ∧
            R = T.killingLinPoly mu ^ k} := by
    intro k _ Q hQ
    let Sp := Submodule.span ℂ
      {R : MvPolynomial (Fin T.r) ℂ |
        ∃ mu : Module.Dual ℂ h, IsDominantIntegral g h Ψ mu ∧
          R = T.killingLinPoly mu ^ k}
    have hLf_span : Submodule.span ℂ
        {R : MvPolynomial (Fin T.r) ℂ |
          ∃ c : Fin T.r → ℕ, R = (∑ a : Fin T.r, (c a : ℂ) • Lf a) ^ k} ≤ Sp := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      let mu : Module.Dual ℂ h := ∑ a : Fin T.r, (c a : ℂ) • fundWt B (T.simpIdx a)
      have hmu_dom : IsDominantIntegral g h Ψ mu := by
        rw [isDominantIntegral_iff_support B hΨ]
        intro j
        refine ⟨c (T.simpIdx.symm j), ?_⟩
        simp only [mu, LinearMap.sum_apply, LinearMap.smul_apply,
          fundWt_apply_coroot, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have hiff : ∀ a : Fin T.r, T.simpIdx a = j ↔ a = T.simpIdx.symm j := fun _ =>
          ⟨fun h1 => by rw [← h1, Equiv.symm_apply_apply],
           fun h1 => by rw [h1, Equiv.apply_symm_apply]⟩
        simp [hiff]
      have hpoly_mu : (∑ a : Fin T.r, (c a : ℂ) • Lf a) = T.killingLinPoly mu := by
        apply hpoly_eq_of_eval; intro lam
        simp [mu, Lf, T.eval_killingLinPoly, dualKilling_sum_right, dualKilling_smul_right,
          Algebra.smul_def]
      rw [hpoly_mu]
      exact Submodule.subset_span ⟨mu, hmu_dom, rfl⟩
    have hprod_Lf : ∀ (m : ℕ) (f : Fin m → Fin T.r), m = k →
        (∏ s : Fin m, Lf (f s)) ∈ Sp := by
      intro m f hmk
      let d : Fin T.r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a =>
        (Finset.univ.filter (fun s : Fin m => f s = a)).card
      have hd_deg : mdeg d = k := by
        have hd_ap : ∀ a : Fin T.r, d a = (Finset.univ.filter (fun s : Fin m => f s = a)).card := fun _ => rfl
        simp only [mdeg, Finsupp.sum_fintype, hd_ap, implies_true]
        have hcard : ∑ a : Fin T.r, (Finset.univ.filter (fun s : Fin m => f s = a)).card =
            (Finset.univ : Finset (Fin m)).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise
            (f := f) (s := Finset.univ) (t := Finset.univ) (fun s _ => Finset.mem_univ (f s))).symm
        rw [hcard, Finset.card_univ, Fintype.card_fin, hmk]
      have hprod_eq : ∏ s : Fin m, Lf (f s) = ∏ a : Fin T.r, Lf a ^ d a := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun s _ => Finset.mem_univ (f s))]
        refine Finset.prod_congr rfl fun a _ => ?_
        have h1 : ∏ s ∈ Finset.univ.filter (fun s : Fin m => f s = a), Lf (f s) =
            ∏ _ ∈ Finset.univ.filter (fun s : Fin m => f s = a), Lf a :=
          Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
        rw [h1, Finset.prod_const]; simp [d]
      rw [hprod_eq]
      exact hLf_span (hd_deg ▸ monomial_mem_span_nat_pow Lf d)
    have hmon_mem : ∀ m : Fin T.r →₀ ℕ, mdeg m = k →
        MvPolynomial.monomial m (1 : ℂ) ∈ Sp := by
      intro m hm
      choose cf hcf using hX_in_Lf
      -- Write `monomial m 1` as a product of `k` factors `X (g s)`!
      have hex_list : ∃ l : List (Fin T.r), l.length = k ∧
          MvPolynomial.monomial m (1 : ℂ) =
            (l.map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ))).prod := by
        let l := m.support.toList.flatMap (fun q => List.replicate (m q) q)
        have hlen_aux : ∀ u : List (Fin T.r),
            (u.flatMap (fun q => List.replicate (m q) q)).length = (u.map (fun q => m q)).sum := by
          intro u; induction u with
          | nil => rfl
          | cons q u ih => simp [ih]
        have hprod_aux : ∀ u : List (Fin T.r),
            ((u.flatMap (fun q => List.replicate (m q) q)).map
              (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ))).prod =
            (u.map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ) ^ m q)).prod := by
          intro u; induction u with
          | nil => rfl
          | cons q u ih => simp [List.map_replicate, ih]
        refine ⟨l, ?_, ?_⟩
        · change (m.support.toList.flatMap _).length = k
          rw [hlen_aux, Finset.sum_map_toList]; exact hm
        · change MvPolynomial.monomial m 1 = ((m.support.toList.flatMap _).map _).prod
          rw [hprod_aux, Finset.prod_map_toList, MvPolynomial.monomial_eq, MvPolynomial.C_1,
            one_mul, Finsupp.prod]
      rcases hex_list with ⟨l, hlen, hmeq⟩
      let gIdx : Fin l.length → Fin T.r := fun s => l.get s
      have hlprod : (l.map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ))).prod =
          ∏ s : Fin l.length, ∑ a : Fin T.r, cf (gIdx s) a • Lf a := by
        rw [Fin.prod_univ_def]
        have h1 : (List.finRange l.length).map
            (fun s => ∑ a : Fin T.r, cf (gIdx s) a • Lf a) =
            l.map (fun q => (MvPolynomial.X q : MvPolynomial (Fin T.r) ℂ)) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, gIdx, List.get_eq_getElem,
            Fin.val_cast, hcf]
        rw [h1]
      rw [hmeq, hlprod, Fintype.prod_sum]
      refine Sp.sum_mem fun f _ => ?_
      have hsc : ∏ s : Fin l.length, cf (gIdx s) (f s) • Lf (f s) =
          (∏ s : Fin l.length, cf (gIdx s) (f s)) • ∏ s : Fin l.length, Lf (f s) := by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib]
      rw [hsc]
      exact Sp.smul_mem _ (hprod_Lf l.length f hlen)
    rw [Q.as_sum]
    refine Sp.sum_mem fun m hm => ?_
    have hsm : MvPolynomial.monomial m (Q.coeff m) =
        Q.coeff m • MvPolynomial.monomial m 1 := by simp [MvPolynomial.smul_monomial]
    rw [hsm]
    refine Sp.smul_mem _ (hmon_mem m ?_)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum, mdeg] using hQ (MvPolynomial.mem_support_iff.mp hm)
  -- Every W-invariant homogeneous polynomial of degree `k ≥ 1` is matched modulo deg `≤ k - 1`
  have hhom_match : ∀ {k : ℕ} (hk : 1 ≤ k) {Q : MvPolynomial (Fin T.r) ℂ},
      Q.IsHomogeneous k → (∀ w : weylGroup B, wAct w Q = Q) →
      ∃ D₀ : EnvCenter g, polyDegLe (T.hcPoly hΨ D₀.1 - Q) (k - 1) := by
    intro k hk Q hQ hQW
    let TopSub : Submodule ℂ (MvPolynomial (Fin T.r) ℂ) :=
      { carrier := {R | ∃ D₀ : EnvCenter g, polyDegLe (T.hcPoly hΨ D₀.1 - R) (k - 1)}
        add_mem' := fun {R₁ R₂} ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ => ⟨D₁ + D₂, by
          have hlin : T.hcPoly hΨ (D₁ + D₂).1 - (R₁ + R₂) =
              (T.hcPoly hΨ D₁.1 - R₁) + (T.hcPoly hΨ D₂.1 - R₂) := by
            change T.hcPoly hΨ (D₁.1 + D₂.1) - (R₁ + R₂) = _
            simp only [hcPoly, map_add]; abel
          rw [hlin]; exact polyDegLe_add h₁ h₂⟩
        zero_mem' := ⟨0, by
          have : T.hcPoly hΨ (0 : EnvCenter g).1 = 0 := by
            change T.hcPoly hΨ 0 = 0; simp [hcPoly]
          rw [this, sub_zero]; exact polyDegLe_zero _⟩
        smul_mem' := fun c R ⟨D₁, h₁⟩ => ⟨c • D₁, by
          have hlin : T.hcPoly hΨ (c • D₁).1 - c • R = c • (T.hcPoly hΨ D₁.1 - R) := by
            change T.hcPoly hΨ (c • D₁.1) - c • R = _
            simp only [hcPoly, map_smul, smul_sub]
          rw [hlin]; exact polyDegLe_smul c h₁⟩ }
    let chToPoly : (Module.Dual ℂ h →₀ ℂ) →ₗ[ℂ] MvPolynomial (Fin T.r) ℂ :=
      Finsupp.lsum ℂ fun nu =>
        LinearMap.toSpanSingleton ℂ (MvPolynomial (Fin T.r) ℂ) (T.killingLinPoly nu ^ k)
    have hch_mem : ∀ (mu' : Module.Dual ℂ h) (hmu' : IsDominantIntegral g h Ψ mu'),
        chToPoly (formalChar B hΨ mu' hmu') ∈ TopSub := by
      intro mu' hmu'
      rcases simpleHW_properties B hΨ mu' hmu' with ⟨hfd, _, _, _, ⟨S, hS⟩⟩
      let _ := hfd
      have heq : chToPoly (formalChar B hΨ mu' hmu') =
          ∑ nu ∈ Classical.choose (simpleHW_properties B hΨ mu' hmu').2.2.2.2,
            (Module.finrank ℂ (modWtSpace (g := g) (h := h)
              (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu') nu) : ℂ) •
              (T.killingLinPoly nu ^ k) := by
        simp [formalChar, chToPoly, map_sum, Finsupp.lsum_single]
      rw [heq]
      exact ⟨T.traceCenter (SimpleHW (g := g) (h := h) (Ψ := Ψ) mu') k,
        T.hcPoly_traceCenter_sub_degLe hΨ _ _
          (Classical.choose_spec (simpleHW_properties B hΨ mu' hmu').2.2.2.2) hk⟩
    have horb_mem : ∀ (mu : Module.Dual ℂ h), IsDominantIntegral g h Ψ mu →
        (∑ w : weylGroup B, T.killingLinPoly (w.1 mu) ^ k) ∈ TopSub := by
      intro mu hmu
      have hspan := orbit_sum_mem_span_formalChar B hΨ mu hmu
      have heq : chToPoly (∑ w : weylGroup B, Finsupp.single (w.1 mu) (1 : ℂ)) =
          ∑ w : weylGroup B, T.killingLinPoly (w.1 mu) ^ k := by
        simp [chToPoly, map_sum, Finsupp.lsum_single]
      rw [← heq]
      refine Submodule.span_induction (fun _ ⟨mu', hmu', hch⟩ => hch ▸ hch_mem mu' hmu')
        (by rw [map_zero]; exact TopSub.zero_mem)
        (fun a b _ _ ha hb => by rw [map_add]; exact TopSub.add_mem ha hb)
        (fun c a _ ha => by rw [map_smul]; exact TopSub.smul_mem c ha) hspan
    let avg : MvPolynomial (Fin T.r) ℂ →ₗ[ℂ] MvPolynomial (Fin T.r) ℂ :=
      ((Fintype.card (weylGroup B) : ℂ)⁻¹) • ∑ w : weylGroup B, (wAct w).toLinearMap
    have havg_Q : avg Q = Q := by
      have hcard : (Fintype.card (weylGroup B) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hns : Fintype.card (weylGroup B) • Q = (Fintype.card (weylGroup B) : ℂ) • Q :=
        (Nat.cast_smul_eq_nsmul ℂ (Fintype.card (weylGroup B)) Q).symm
      simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
        hQW, Finset.sum_const, Finset.card_univ, hns, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    rw [← havg_Q]
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact TopSub.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact TopSub.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact TopSub.smul_mem c ha)
      (hhom_span_dom hk hQ)
    rintro _ ⟨mu, hmu, rfl⟩
    simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
      hwAct_killing]
    refine TopSub.smul_mem _ ?_
    have hinv_sum : ∑ w : weylGroup B, T.killingLinPoly (w⁻¹.1 mu) ^ k =
        ∑ w : weylGroup B, T.killingLinPoly (w.1 mu) ^ k :=
      Equiv.sum_comp (Equiv.inv (weylGroup B)) (fun w => T.killingLinPoly (w.1 mu) ^ k)
    rw [hinv_sum]; exact horb_mem mu hmu
  -- Strong induction on total degree `d`!
  suffices hD : ∀ (d : ℕ) (P : MvPolynomial (Fin T.r) ℂ),
      polyDegLe P d → (∀ w : weylGroup B, wAct w P = P) →
      ∃ D : EnvCenter g, T.hcPoly hΨ D.1 = P by
    intro P hPW
    exact hD P.totalDegree P (polyDegLe_of_totalDegree_le le_rfl) fun w =>
      hpoly_eq_of_eval _ _ fun lam => (hwAct_eval w P lam).trans (hPW w lam)
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPdeg hPW
    by_cases hd0 : d = 0
    · subst hd0
      have hC : P = MvPolynomial.C (P.coeff 0) := by
        conv_lhs => rw [P.as_sum]
        have hsub : P.support ⊆ {0} := by
          intro m hm; rw [Finset.mem_singleton]
          have h0 : mdeg m = 0 := Nat.eq_zero_of_le_zero (hPdeg m hm)
          ext q
          by_contra hne
          have hle : m q ≤ mdeg m :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
          have h0 : mdeg m ≤ 0 := hPdeg m hm
          exact hne (Nat.eq_zero_of_le_zero (le_trans hle h0))
        rw [Finset.sum_subset hsub (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]),
          Finset.sum_singleton, MvPolynomial.monomial_zero']
      refine ⟨⟨algebraMap ℂ (EnvAlg g) (P.coeff 0), Subalgebra.algebraMap_mem _ _⟩, ?_⟩
      have hcart : algebraMap ℂ (EnvAlg g) (P.coeff 0) =
          cartanToEnv g h (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ h) (P.coeff 0)) :=
        (AlgHom.commutes (cartanToEnv g h) (P.coeff 0)).symm
      change T.hcPoly hΨ (algebraMap ℂ (EnvAlg g) (P.coeff 0)) = P
      rw [hcart, hcPoly, T.hcProj_cartanToEnv, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, ← hC]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let Qd := MvPolynomial.homogeneousComponent d P
      have hQd_hom : Qd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
      have hP_split : P = ∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i P := by
        have htd : P.totalDegree ≤ d := totalDegree_le_of_polyDegLe hPdeg
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
        exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ htd)) fun i _ hi =>
          MvPolynomial.homogeneousComponent_eq_zero i P (by
            have := Finset.mem_range.not.mp hi; omega)
      have hQd_W : ∀ w : weylGroup B, wAct w Qd = Qd := by
        intro w
        have h1 : ∑ i ∈ Finset.range (d + 1), wAct w (MvPolynomial.homogeneousComponent i P) = P := by
          rw [← map_sum, ← hP_split, hPW w]
        have hcomp := congrArg (MvPolynomial.homogeneousComponent d) h1
        rw [map_sum] at hcomp
        have hterm : ∀ i ∈ Finset.range (d + 1),
            MvPolynomial.homogeneousComponent d
              (wAct w (MvPolynomial.homogeneousComponent i P)) =
            if i = d then wAct w Qd else 0 := by
          intro i _
          have hhi := hwAct_hom w (MvPolynomial.homogeneousComponent_isHomogeneous i P)
          by_cases hid : i = d
          · subst hid
            rw [if_pos rfl]
            ext m
            rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs with hm
            · rfl
            · symm; by_contra hne
              have hwd : (m.weight 1 : ℕ) = Finsupp.degree m := by
                simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]; rfl
              have hne' : MvPolynomial.coeff m
                  (wAct w (MvPolynomial.homogeneousComponent i P)) ≠ 0 := hne
              have h1 : (m.weight 1 : ℕ) = i := @hhi m hne'
              exact hm (hwd ▸ h1)
          · ext m
            rw [if_neg hid, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
            split_ifs with hm
            · by_contra hne
              have hwd : (m.weight 1 : ℕ) = Finsupp.degree m := by
                simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]; rfl
              have h1 : (m.weight 1 : ℕ) = i := @hhi m hne
              exact hid ((hwd ▸ h1).symm.trans hm)
            · rfl
        rw [Finset.sum_congr rfl hterm] at hcomp
        simpa [Qd] using hcomp
      have hP_sub_Qd : polyDegLe (P - Qd) (d - 1) := by
        have heq : P - Qd = ∑ i ∈ Finset.range d, MvPolynomial.homogeneousComponent i P := by
          conv_lhs => rw [hP_split, Finset.sum_range_succ]
          simp [Qd]
        rw [heq]
        refine polyDegLe_sum _ _ fun i hi => ?_
        have hid : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        refine polyDegLe_of_totalDegree_le (le_trans ?_ hid)
        exact (MvPolynomial.homogeneousComponent_isHomogeneous i P).totalDegree_le
      rcases hhom_match hd1 hQd_hom hQd_W with ⟨D₀, hD₀⟩
      let R : MvPolynomial (Fin T.r) ℂ := P - T.hcPoly hΨ D₀.1
      have hR_deg : polyDegLe R (d - 1) := by
        have hsp : R = (P - Qd) + -(T.hcPoly hΨ D₀.1 - Qd) := by simp only [R]; abel
        rw [hsp]
        refine polyDegLe_add hP_sub_Qd ?_
        simpa using polyDegLe_smul (-1 : ℂ) hD₀
      have hD₀_W : ∀ w : weylGroup B, wAct w (T.hcPoly hΨ D₀.1) = T.hcPoly hΨ D₀.1 := fun w =>
        hpoly_eq_of_eval _ _ fun lam => by
          rw [hwAct_eval, T.eval_hcPoly hΨ, T.eval_hcPoly hΨ,
            harishChandraChar_weyl_inv B hΨ D₀ w lam]
      have hR_W : ∀ w : weylGroup B, wAct w R = R := fun w => by
        show wAct w (P - T.hcPoly hΨ D₀.1) = P - T.hcPoly hΨ D₀.1
        rw [map_sub, hPW w, hD₀_W w]
      rcases ih (d - 1) (by omega) R hR_deg hR_W with ⟨D₁, hD₁⟩
      refine ⟨⟨D₀.1 + D₁.1, (EnvCenter g).add_mem D₀.2 D₁.2⟩, ?_⟩
      have hadd : T.hcPoly hΨ (D₀.1 + D₁.1) = T.hcPoly hΨ D₀.1 + T.hcPoly hΨ D₁.1 := by
        unfold hcPoly; rw [map_add, map_add, map_add]
      rw [hadd, hD₁, add_sub_cancel]

/-- Real finite power-sum support equality via nonneg square polynomials: if `x, y : ι → ℝ` on a
nonempty `Fintype ι` of size `m` satisfy `∑ a, x a ^ k = ∑ a, y a ^ k` for all `1 ≤ k ≤ 4 * m`,
then `image x univ = image y univ`. -/
lemma finset_image_eq_of_power_sums {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * Fintype.card ι →
      ∑ a : ι, x a ^ k = ∑ a : ι, y a ^ k) :
    Finset.univ.image x = Finset.univ.image y := by
  have hpow0 : ∀ k : ℕ, k ≤ 4 * Fintype.card ι →
      ∑ a : ι, x a ^ k = ∑ a : ι, y a ^ k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · exact hpow k (Nat.pos_of_ne_zero hk0) hk
  have hpoly : ∀ Q : Polynomial ℝ, Q.natDegree ≤ 4 * Fintype.card ι →
      ∑ a : ι, Polynomial.eval (x a) Q = ∑ a : ι, Polynomial.eval (y a) Q := by
    intro Q hQ
    have hexp : ∀ r : ℝ, Polynomial.eval r Q =
        ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * r ^ k := fun r =>
      Polynomial.eval_eq_sum_range r
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_comm (t := Finset.range (Q.natDegree + 1))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      hpow0 k (by have := Finset.mem_range.mp hk; omega)]
  have hsub : ∀ (u v : ι → ℝ),
      (∀ Q : Polynomial ℝ, Q.natDegree ≤ 4 * Fintype.card ι →
        ∑ a : ι, Polynomial.eval (u a) Q = ∑ a : ι, Polynomial.eval (v a) Q) →
      Finset.univ.image u ⊆ Finset.univ.image v := by
    intro u v hp r hr
    rcases Finset.mem_image.mp hr with ⟨a₀, _, rfl⟩
    let U : Finset ℝ := (Finset.univ.image u ∪ Finset.univ.image v).erase (u a₀)
    have hU_card : U.card ≤ 2 * Fintype.card ι := by
      calc U.card ≤ (Finset.univ.image u ∪ Finset.univ.image v).card := Finset.card_erase_le
        _ ≤ (Finset.univ.image u).card + (Finset.univ.image v).card := Finset.card_union_le _ _
        _ ≤ Fintype.card ι + Fintype.card ι :=
          add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * Fintype.card ι := by ring
    let Q : Polynomial ℝ := ∏ z ∈ U, (Polynomial.X - Polynomial.C z) ^ 2
    have hQ_deg : Q.natDegree ≤ 4 * Fintype.card ι := by
      have h1 : Q.natDegree ≤ ∑ z ∈ U, ((Polynomial.X - Polynomial.C z) ^ 2).natDegree :=
        Polynomial.natDegree_prod_le U _
      have h2 : ∀ z : ℝ, ((Polynomial.X - Polynomial.C z) ^ 2).natDegree ≤ 2 := fun z => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      calc Q.natDegree ≤ ∑ _ ∈ U, 2 := h1.trans (Finset.sum_le_sum fun z _ => h2 z)
        _ = 2 * U.card := by simp [mul_comm]
        _ ≤ 4 * Fintype.card ι := by omega
    have hQ_eval : ∀ t : ℝ, Polynomial.eval t Q = ∏ z ∈ U, (t - z) ^ 2 := fun t => by
      simp [Q, Polynomial.eval_prod]
    have hQ_nn : ∀ t : ℝ, 0 ≤ Polynomial.eval t Q := fun t => by
      rw [hQ_eval]; exact Finset.prod_nonneg fun z _ => sq_nonneg _
    have hQ_a₀ : 0 < Polynomial.eval (u a₀) Q := by
      rw [hQ_eval]
      exact Finset.prod_pos fun z hz =>
        sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)
    have hlhs_pos : 0 < ∑ a : ι, Polynomial.eval (u a) Q :=
      lt_of_lt_of_le hQ_a₀ (Finset.single_le_sum (fun a _ => hQ_nn (u a)) (Finset.mem_univ a₀))
    rw [hp Q hQ_deg] at hlhs_pos
    have hex_v : ∃ b : ι, Polynomial.eval (v b) Q ≠ 0 := by
      by_contra! hall
      simp [hall] at hlhs_pos
    rcases hex_v with ⟨b, hb⟩
    have hvb_eq : v b = u a₀ := by
      by_contra hne
      have hmem : v b ∈ U := Finset.mem_erase.mpr
        ⟨hne, Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ b))⟩
      apply hb
      rw [hQ_eval]
      exact Finset.prod_eq_zero hmem (by simp)
    exact hvb_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ b)
  exact Finset.Subset.antisymm (hsub x y hpoly) (hsub y x fun Q hQ => (hpoly Q hQ).symm)

/-- Main theorem: existence of a single central element `D ∈ Z(U(g))` whose Harish-Chandra
character `λ ↦ χ_λ(D)` is injective on the set of dominant integral weights. -/
theorem solution
    (g : Type u) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (Ψ : Set h.root) (hΨ : IsPositiveRootSystem g h Ψ) :
    ∃ D : EnvCenter g,
      Set.InjOn (fun lam : Module.Dual ℂ h => harishChandraChar g h Ψ lam D)
        {lam | IsDominantIntegral g h Ψ lam} := by
  classical
  rcases hΨ with ⟨B, hΨ_eq⟩
  let T := mkTriData B
  have _ : Finite (weylGroup B) := weylGroup_finite B
  let _ : Fintype (weylGroup B) := Fintype.ofFinite (weylGroup B)
  let mW : ℕ := Fintype.card (weylGroup B)
  -- Finite family of central elements realizing `λ ↦ ∑_{w : W} ⟨w λ, ω_i⟩_κ ^ (k + 1)`
  let Idx := B.support × Fin (4 * mW)
  have hex_Z : ∀ idx : Idx, ∃ Z : EnvCenter g,
      ∀ lam : Module.Dual ℂ h,
        harishChandraChar g h Ψ lam Z =
          ∑ w : weylGroup B,
            dualKilling (w.1 lam) (fundWt B idx.1) ^ (idx.2.1 + 1) := by
    rintro ⟨i, k⟩
    let P : MvPolynomial (Fin T.r) ℂ :=
      ∑ w : weylGroup B, T.killingLinPoly (w⁻¹.1 (fundWt B i)) ^ (k.1 + 1)
    have heval_P : ∀ lam : Module.Dual ℂ h,
        MvPolynomial.eval (fun q => lam (T.bH q)) P =
          ∑ w : weylGroup B, dualKilling (w.1 lam) (fundWt B i) ^ (k.1 + 1) := by
      intro lam
      simp only [P, map_sum, map_pow, T.eval_killingLinPoly]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      have h1 := dualKilling_weylGroup B w lam (w⁻¹.1 (fundWt B i))
      have h2 : w.1 (w⁻¹.1 (fundWt B i)) = fundWt B i := w.1.apply_symm_apply _
      rw [h2] at h1; exact h1.symm
    have hPW : ∀ (w₀ : weylGroup B) (lam : Module.Dual ℂ h),
        MvPolynomial.eval (fun q => w₀.1 lam (T.bH q)) P =
          MvPolynomial.eval (fun q => lam (T.bH q)) P := by
      intro w₀ lam
      rw [heval_P, heval_P]
      exact Finset.sum_bij (fun w _ => w * w₀) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h1 => mul_right_cancel h1)
        (fun w _ => ⟨w * w₀⁻¹, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rcases T.harishChandra_surj hΨ_eq P hPW with ⟨Z, hZ⟩
    refine ⟨Z, fun lam => ?_⟩
    rw [← T.eval_hcPoly hΨ_eq lam Z, hZ, heval_P]
  choose Zfam hZfam using hex_Z
  -- Finite family `Zfam` separates every pair of distinct dominant integral weights!
  have hsep : ∀ {l₁ l₂ : Module.Dual ℂ h},
      IsDominantIntegral g h Ψ l₁ → IsDominantIntegral g h Ψ l₂ →
      (∀ idx : Idx, harishChandraChar g h Ψ l₁ (Zfam idx) =
        harishChandraChar g h Ψ l₂ (Zfam idx)) →
      l₁ = l₂ := by
    intro l₁ l₂ hl₁ hl₂ heq
    have hfund_eq : ∀ i : B.support,
        dualKilling l₁ (fundWt B i) = dualKilling l₂ (fundWt B i) := by
      intro i
      have hrat₁ : ∀ w : weylGroup B,
          ∃ q : ℚ, dualKilling (w.1 l₁) (fundWt B i) = (q : ℂ) := fun w =>
        dualKilling_integral_fundWt_rat B
          (isIntegralWt_weyl B w (isIntegralWt_of_dom B hΨ_eq hl₁)) i
      have hrat₂ : ∀ w : weylGroup B,
          ∃ q : ℚ, dualKilling (w.1 l₂) (fundWt B i) = (q : ℂ) := fun w =>
        dualKilling_integral_fundWt_rat B
          (isIntegralWt_weyl B w (isIntegralWt_of_dom B hΨ_eq hl₂)) i
      choose q₁ hq₁ using hrat₁
      choose q₂ hq₂ using hrat₂
      let x₁ : weylGroup B → ℝ := fun w => (q₁ w : ℝ)
      let x₂ : weylGroup B → ℝ := fun w => (q₂ w : ℝ)
      have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * mW →
          ∑ w : weylGroup B, x₁ w ^ k = ∑ w : weylGroup B, x₂ w ^ k := by
        intro k hk1 hkle
        let kf : Fin (4 * mW) := ⟨k - 1, by omega⟩
        have hkf : kf.1 + 1 = k := by simp [kf]; omega
        have hC := heq (i, kf)
        rw [hZfam, hZfam, hkf] at hC
        have h1 : ((∑ w : weylGroup B, x₁ w ^ k : ℝ) : ℂ) =
            ∑ w : weylGroup B, dualKilling (w.1 l₁) (fundWt B i) ^ k := by
          push_cast
          exact Finset.sum_congr rfl fun w _ => by simp [x₁, hq₁ w]
        have h2 : ((∑ w : weylGroup B, x₂ w ^ k : ℝ) : ℂ) =
            ∑ w : weylGroup B, dualKilling (w.1 l₂) (fundWt B i) ^ k := by
          push_cast
          exact Finset.sum_congr rfl fun w _ => by simp [x₂, hq₂ w]
        exact Complex.ofReal_injective (h1.trans (hC.trans h2.symm))
      have himg : Finset.univ.image x₁ = Finset.univ.image x₂ :=
        finset_image_eq_of_power_sums x₁ x₂ hpow
      have hmax_is_one : ∀ {l : Module.Dual ℂ h} (hl : IsDominantIntegral g h Ψ l)
          (qf : weylGroup B → ℚ)
          (hqf : ∀ w, dualKilling (w.1 l) (fundWt B i) = (qf w : ℂ))
          (w : weylGroup B), (qf w : ℝ) ≤ (qf 1 : ℝ) := by
        intro l hl qf hqf w
        rcases weyl_dom_le B hΨ_eq hl w with ⟨c, hc⟩
        rcases root_dualKilling_self_rat_pos i.1 with ⟨qi, hqi_pos, hqi⟩
        have hdiffC : (qf 1 : ℂ) - (qf w : ℂ) = (c i : ℂ) * ((qi : ℂ) / 2) := by
          have hl1 : (1 : weylGroup B).1 l = l := rfl
          rw [← hqf 1, ← hqf w, hl1, ← dualKilling_sub_left, hc, dualKilling_sum_left]
          have hterm : ∀ j : B.support,
              dualKilling ((c j : ℂ) • (j.1.1 : Module.Dual ℂ h)) (fundWt B i) =
                if i = j then (c i : ℂ) * ((qi : ℂ) / 2) else 0 := by
            intro j
            rw [dualKilling_smul_left, dualKilling_comm, dualKilling_fundWt_simple]
            split_ifs with hij
            · subst hij; rw [hqi]
            · ring
          simp [hterm]
        have hdiffQ : qf 1 - qf w = (c i : ℚ) * (qi / 2) := by exact_mod_cast hdiffC
        have hnn : (0 : ℚ) ≤ qf 1 - qf w := by
          rw [hdiffQ]
          exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hqi_pos.le (by norm_num))
        exact_mod_cast sub_nonneg.mp hnn
      have hne1 : (Finset.univ.image x₁).Nonempty := ⟨x₁ 1, Finset.mem_image_of_mem x₁ (Finset.mem_univ 1)⟩
      have hne2 : (Finset.univ.image x₂).Nonempty := ⟨x₂ 1, Finset.mem_image_of_mem x₂ (Finset.mem_univ 1)⟩
      have hm1 : (Finset.univ.image x₁).max' hne1 = x₁ 1 :=
        le_antisymm
          (Finset.max'_le _ _ _ fun _ hr => by
            rcases Finset.mem_image.mp hr with ⟨w, _, rfl⟩
            exact hmax_is_one hl₁ q₁ hq₁ w)
          (Finset.le_max' _ _ (Finset.mem_image_of_mem x₁ (Finset.mem_univ 1)))
      have hm2 : (Finset.univ.image x₂).max' hne2 = x₂ 1 :=
        le_antisymm
          (Finset.max'_le _ _ _ fun _ hr => by
            rcases Finset.mem_image.mp hr with ⟨w, _, rfl⟩
            exact hmax_is_one hl₂ q₂ hq₂ w)
          (Finset.le_max' _ _ (Finset.mem_image_of_mem x₂ (Finset.mem_univ 1)))
      have hx12 : x₁ 1 = x₂ 1 := by
        rw [← hm1, ← hm2]; simp [himg]
      have hq12 : q₁ 1 = q₂ 1 := Rat.cast_injective (α := ℝ) hx12
      have h1 : dualKilling l₁ (fundWt B i) = (q₁ 1 : ℂ) := hq₁ 1
      have h2 : dualKilling l₂ (fundWt B i) = (q₂ 1 : ℂ) := hq₂ 1
      rw [h1, h2, hq12]
    refine dualKilling_nondeg fun mu => ?_
    rw [dual_eq_sum_fundWt B mu, dualKilling_sum_right, dualKilling_sum_right]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dualKilling_smul_right, dualKilling_smul_right, hfund_eq i]
  -- Combine `Zfam` along an uncountable real moment curve avoiding all pairwise root sets!
  let nZ : ℕ := Fintype.card Idx
  let eZ : Fin nZ ≃ Idx := (Fintype.equivFin Idx).symm
  let Z : Fin nZ → EnvCenter g := fun a => Zfam (eZ a)
  let Dom : Set (Module.Dual ℂ h) := {lam | IsDominantIntegral g h Ψ lam}
  have hDom_cnt : Dom.Countable := by
    let toNat : Dom → (Fin T.r → ℕ) := fun l q =>
      Classical.choose ((isDominantIntegral_iff_support B hΨ_eq l.1).mp l.2 (T.simpIdx q))
    have hinj : Function.Injective toNat := by
      intro l₁ l₂ h12
      apply Subtype.ext; apply T.bH.ext; intro q
      have h1 := Classical.choose_spec
        ((isDominantIntegral_iff_support B hΨ_eq l₁.1).mp l₁.2 (T.simpIdx q))
      have h2 := Classical.choose_spec
        ((isDominantIntegral_iff_support B hΨ_eq l₂.1).mp l₂.2 (T.simpIdx q))
      rw [T.bH_apply, h1, h2]
      exact congrArg (fun n : ℕ => (n : ℂ)) (congrFun h12 q)
    have _ : Countable Dom := Function.Injective.countable hinj
    exact Set.to_countable Dom
  have _ : Countable Dom := hDom_cnt.to_subtype
  let Pairs : Set (Dom × Dom) := {p | p.1 ≠ p.2}
  have hPairs_cnt : Pairs.Countable := Set.to_countable Pairs
  let pairPoly : Dom × Dom → Polynomial ℂ := fun p =>
    ∑ a : Fin nZ,
      Polynomial.monomial a.1
        (harishChandraChar g h Ψ p.1.1 (Z a) - harishChandraChar g h Ψ p.2.1 (Z a))
  have hpairPoly_ne : ∀ p ∈ Pairs, pairPoly p ≠ 0 := by
    intro p hp h0
    apply hp
    apply Subtype.ext
    refine hsep p.1.2 p.2.2 fun idx => ?_
    let a := eZ.symm idx
    have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff a.1) h0
    simp only [pairPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hc
    have hiff : ∀ b : Fin nZ, b.1 = a.1 ↔ b = a := fun b => Fin.ext_iff.symm
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
    have hZa : Z a = Zfam idx := by simp [Z, a]
    rw [← hZa]
    exact sub_eq_zero.mp hc
  let badSet : Set ℝ := ⋃ p ∈ Pairs, {t : ℝ | Polynomial.eval (t : ℂ) (pairPoly p) = 0}
  have hbad_cnt : badSet.Countable := by
    refine hPairs_cnt.biUnion fun p hp => ?_
    have hne : pairPoly p ≠ 0 := hpairPoly_ne p hp
    have hfin_c : {z : ℂ | Polynomial.eval z (pairPoly p) = 0}.Finite := by
      refine (pairPoly p).roots.toFinset.finite_toSet.subset fun z hz => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hz
    exact (hfin_c.preimage Complex.ofReal_injective.injOn).countable
  have hex_t : ∃ t₀ : ℝ, t₀ ∉ badSet := by
    by_contra! hall
    have huniv : (Set.univ : Set ℝ) = badSet := (Set.eq_univ_of_forall hall).symm
    have hcntR : Countable ℝ := Set.countable_univ_iff.mp (huniv ▸ hbad_cnt)
    have hle := Cardinal.mk_le_aleph0 (α := ℝ)
    rw [Cardinal.mk_real] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  rcases hex_t with ⟨t₀, ht₀⟩
  let D : EnvCenter g := ∑ a : Fin nZ, ((t₀ : ℂ) ^ a.1) • Z a
  refine ⟨D, fun l₁ hl₁ l₂ hl₂ hchar => ?_⟩
  by_contra hne
  let p : Dom × Dom := (⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩)
  have hp : p ∈ Pairs := fun he => hne (congrArg Subtype.val (congrArg Prod.fst (rfl : p = p) ▸ he))
  have hlin : ∀ l : Module.Dual ℂ h,
      harishChandraChar g h Ψ l D =
        ∑ a : Fin nZ, ((t₀ : ℂ) ^ a.1) * harishChandraChar g h Ψ l (Z a) := by
    intro l
    have hDcoe : (D : EnvAlg g) = ∑ a : Fin nZ, ((t₀ : ℂ) ^ a.1) • (Z a : EnvAlg g) := by
      simp only [D, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    rw [T.harishChandraChar_eq hΨ_eq, hDcoe]
    simp only [map_sum, map_smul, smul_eq_mul, T.harishChandraChar_eq hΨ_eq]
  have hev : Polynomial.eval (t₀ : ℂ) (pairPoly p) = 0 := by
    simp only [pairPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, p]
    have hdiff : ∑ a : Fin nZ,
        (harishChandraChar g h Ψ l₁ (Z a) - harishChandraChar g h Ψ l₂ (Z a)) * (t₀ : ℂ) ^ a.1 =
        harishChandraChar g h Ψ l₁ D - harishChandraChar g h Ψ l₂ D := by
      rw [hlin l₁, hlin l₂, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hch : harishChandraChar g h Ψ l₁ D = harishChandraChar g h Ψ l₂ D := hchar
    rw [hdiff, hch, sub_self]
  exact ht₀ (Set.mem_iUnion₂.mpr ⟨p, hp, hev⟩)

end SurjectivityAndSeparator

end Mo347531

theorem OMA.solution : type_of% @OMA.S_mo_347531.main :=
  @Mo347531.solution
