import OMAReductions.R_Erdos101_erdos_101_R29
import Mathlib

/-!
# Erdos101.erdos_101.R29.H1 — parameter-count polynomial vanishing

For every `d : ℕ` and every finite `A ⊆ ℝ²` with `2 * |A| < (d + 1) * (d + 2)`, there is a
nonzero bivariate polynomial `P` of total degree `≤ d` vanishing on `A`.

Route: `MvPolynomial.restrictTotalDegree (Fin 2) ℝ d` (the submodule of polynomials of total
degree `≤ d`) is definitionally `restrictSupport ℝ T` where `T` is the exponent set
`{s : Fin 2 →₀ ℕ | s.sum .. ≤ d}`.  Since `Fin 2` has two coordinates, `T` is in bijection
with the integer triangle `tri d` via the canonical form
`s = single 0 (s 0) + single 1 (s 1)`.  Hence `Wd d` has a basis indexed by `tri d`
(`basisRestrictSupport` reindexed), so `finrank ℝ (Wd d) = |tri d| = (d+1)(d+2)/2 > |A|`.
The evaluation map `Wd d → (A → ℝ)` cannot be injective; a nonzero kernel element is the
required polynomial.
-/

namespace OMAProofR29H1
open MvPolynomial Finsupp Finset Submodule LinearMap BigOperators
open scoped Classical

noncomputable section

abbrev Wd (d : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) := restrictTotalDegree (Fin 2) ℝ d

abbrev Tset (d : ℕ) : Set (Fin 2 →₀ ℕ) := {s : Fin 2 →₀ ℕ | s.sum (fun _ e => e) ≤ d}

lemma ne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide

lemma zne1 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

/-- Coordinate projections of the canonical exponent parametrization. -/
lemma e0 (a b : ℕ) : (single (0 : Fin 2) a + single (1 : Fin 2) b) 0 = a := by
  rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl, Finsupp.single_apply, if_neg ne10,
    add_zero]

lemma e1 (a b : ℕ) : (single (0 : Fin 2) a + single (1 : Fin 2) b) 1 = b := by
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg zne1, if_pos rfl,
    zero_add]

/-- Every exponent on `Fin 2` is in canonical form. -/
lemma can_form (s : Fin 2 →₀ ℕ) : s = single (0 : Fin 2) (s 0) + single (1 : Fin 2) (s 1) :=
  Finsupp.ext fun i => by
    fin_cases i <;> simpa [e0, e1]

/-- The sum of the coordinates of a canonical exponent is the sum of its entries. -/
lemma sum_can (a b : ℕ) :
    (single (0 : Fin 2) a + single (1 : Fin 2) b).sum (fun _ e => e) = a + b := by
  have h0 : (single (0 : Fin 2) a).sum (fun _ e => e) = a :=
    Finsupp.sum_single_index (show ((fun _ (e : ℕ) => e) (0 : Fin 2) 0 = 0) from rfl)
  have h1 : (single (1 : Fin 2) b).sum (fun _ e => e) = b :=
    Finsupp.sum_single_index (show ((fun _ (e : ℕ) => e) (1 : Fin 2) 0 = 0) from rfl)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), h0, h1]

/-- The integer triangle of side `d + 1`. -/
def triN (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)

/-- The exponent triangle: all monomial exponents of total degree at most `d`. -/
def tri (d : ℕ) : Finset (Fin 2 →₀ ℕ) := (triN d).image (fun p => single (0 : Fin 2) p.1 +
  single (1 : Fin 2) p.2)

/-- Membership in `tri d` is exactly the total-degree bound. -/
lemma mem_tri (d : ℕ) (s : Fin 2 →₀ ℕ) :
    s ∈ (tri d : Set (Fin 2 →₀ ℕ)) ↔ s.sum (fun _ e => e) ≤ d := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show s ∈ tri d from h)
    have hpf := Finset.mem_filter.mp hp
    rw [sum_can]
    exact hpf.2
  · intro hs
    have key : s 0 + s 1 ≤ d := by
      have h2 := hs
      rw [can_form s] at h2
      rw [sum_can] at h2
      exact h2
    have hpair : ((s 0, s 1) : ℕ × ℕ) ∈ triN d := by
      show ((s 0, s 1) : ℕ × ℕ) ∈
          (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun q => q.1 + q.2 ≤ d)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right (s 0) (s 1)).trans key)),
            Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left (s 1) (s 0)).trans key))⟩,
          key⟩
    rw [can_form s]
    exact Finset.mem_image_of_mem (fun q : ℕ × ℕ => single (0 : Fin 2) q.1 + single (1 : Fin 2) q.2)
      hpair

/-- The canonical parametrization is injective. -/
lemma can_inj (a b a' b' : ℕ) :
    (single (0 : Fin 2) a + single (1 : Fin 2) b =
        single (0 : Fin 2) a' + single (1 : Fin 2) b') → (a, b) = (a', b') := by
  intro h
  refine Prod.ext ?_ ?_
  · have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
    rwa [e0, e0] at h0
  · have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) h
    rwa [e1, e1] at h1

lemma tri_card (d : ℕ) : (tri d).card = (triN d).card :=
  Finset.card_image_of_injOn fun p _ q _ h => can_inj p.1 p.2 q.1 q.2 h

/-- Twice the triangle count is `(d+1)(d+2)`. -/
lemma two_mul_tri_card (d : ℕ) : 2 * (triN d).card = (d + 1) * (d + 2) := by
  have hkey : ∀ n : ℕ, 2 * (triN n).card = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ d ih =>
      have hsplit : triN (d + 1) =
          (triN d : Finset (ℕ × ℕ)) ∪ (Finset.range (d + 2)).image (fun i => (d + 1 - i, i)) := by
        ext p
        constructor
        · intro h
          cases p with
          | mk x y =>
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp h
            obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hp1
            have hxb : x < d + 2 := Finset.mem_range.mp hr1
            have hyb : y < d + 2 := Finset.mem_range.mp hr2
            by_cases hsum : x + y ≤ d
            · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                  hsum⟩))
            · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
                ⟨y, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩))
        · intro h
          rcases Finset.mem_union.mp h with h1 | h2
          · cases p with
            | mk x y =>
              obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp h1
              obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hp1
              have hxb : x < d + 1 := Finset.mem_range.mp hr1
              have hyb : y < d + 1 := Finset.mem_range.mp hr2
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                  by omega⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
            have hib : i < d + 2 := Finset.mem_range.mp hi
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hib⟩, by omega⟩
      have hcardimg :
          ((Finset.range (d + 2)).image (fun i => (d + 1 - i, i))).card = d + 2 := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro i j hij
        exact congrArg Prod.snd hij
      have hdisj : Disjoint (triN d)
          ((Finset.range (d + 2)).image (fun i => (d + 1 - i, i))) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        have hp := Finset.mem_filter.mp h1
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcardimg]
      have h1 : (d + 2) * (d + 3) = (d + 1) * (d + 2) + 2 * (d + 2) := by ring
      nlinarith
  exact hkey d

/-- The triangle is in bijection with the abstract exponent set `Tset d`. -/
def triEquiv (d : ℕ) : ↑(tri d) ≃ ↑(Tset d) where
  toFun s := ⟨s.1, (mem_tri d s.1).mp s.2⟩
  invFun s := ⟨s.1, (mem_tri d s.1).mpr s.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `Wd d` has a basis indexed by the finite set `tri d`. -/
noncomputable def basisTri (d : ℕ) : Module.Basis (↑(tri d)) ℝ (Wd d) :=
  (basisRestrictSupport (R := ℝ) (Tset d)).reindex (triEquiv d).symm

/-- The space of degree-`d` bivariate polynomials has dimension `|tri d|`. -/
lemma finrank_Wd (d : ℕ) : Module.finrank ℝ (Wd d) = (tri d).card := by
  have e : ↥(Wd d) ≃ₗ[ℝ] (↑(tri d) →₀ ℝ) := (basisTri d).repr
  rw [LinearEquiv.finrank_eq e, Module.finrank_finsupp_self, Fintype.card_coe]

/-- The evaluation map on `A` restricted to degree `d`. -/
def evalW (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Wd d →ₗ[ℝ] ((a : ↥A) → ℝ) where
  toFun p := fun a => MvPolynomial.eval (fun i => ((a : EuclideanSpace ℝ (Fin 2)) i)) ↑p
  map_add' := by
    intro p q
    ext a
    exact (MvPolynomial.eval (fun i => ((a : EuclideanSpace ℝ (Fin 2)) i))).map_add
      (↑p) (↑q)
  map_smul' := by
    intro c p
    ext a
    exact (MvPolynomial.eval₂AlgHom ℝ (fun i => ((a : EuclideanSpace ℝ (Fin 2)) i))).toLinearMap.map_smul c (↑p)

theorem main : OMA.R_Erdos101_erdos_101_R29.H1 := by
  intro d A hcard
  classical
  have hfin : Module.finrank ℝ (Wd d) = (tri d).card := finrank_Wd d
  have hlt : (tri d).card > A.card := by
    have h2 := two_mul_tri_card d
    have h3 : 2 * (tri d).card = (d + 1) * (d + 2) := by
      rw [tri_card, two_mul_tri_card]
    omega
  -- the evaluation map cannot be injective: the source is bigger than the target
  have hne : ¬Function.Injective (evalW d A) := by
    intro hinj
    have h1 : Module.finrank ℝ (Wd d) ≤ Module.finrank ℝ ((a : ↥A) → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have h2 : Module.finrank ℝ ((a : ↥A) → ℝ) = A.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have h3 : (tri d).card ≤ A.card := by
      rw [← hfin, ← h2]
      exact h1
    omega
  -- two distinct elements with the same values on `A`; their difference is the kernel element
  obtain ⟨x, y, hfe, hne2⟩ :
      ∃ x y : Wd d, evalW d A x = evalW d A y ∧ x ≠ y := by
    by_contra hcon
    refine hne fun a b hab => ?_
    by_contra hne3
    exact hcon ⟨a, b, hab, hne3⟩
  refine ⟨(x - y).1, ?_, ?_, ?_⟩
  · intro h
    exact hne2 (sub_eq_zero.mp (Subtype.ext h))
  · have hmem : ((x - y).1 : MvPolynomial (Fin 2) ℝ) ∈ restrictTotalDegree (Fin 2) ℝ d :=
      (x - y).2
    rw [mem_restrictTotalDegree] at hmem
    exact hmem
  · intro a ha
    have hzero : evalW d A (x - y) = 0 := by
      ext z
      rw [map_sub, hfe, sub_self]
    have h1 := congrFun hzero ⟨a, ha⟩
    simpa [evalW] using h1

end

end OMAProofR29H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R29.H1 := OMAProofR29H1.main
