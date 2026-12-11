import OMAStatements.S_mo_357671

/-!
A nonzero monomial product has monomial factors. The smallest and largest
indices in each finite support contribute uniquely at the extreme indices
of the product. Apply this to the images of the two Cartan monomials.
The coproduct of the sum of the first two Weyl generators then has at most
two monomials, but the prescribed coproduct has four distinct ones.
-/

open Module
open scoped BigOperators

namespace WeylProof

section Support

variable {G V : Type*} [Ring V] [Algebra ℂ V]

private theorem repr_smul_monomial (b : Basis G ℂ V) (c : ℂ) (i : G) :
    b.repr (c • b i) = Finsupp.single i c := by
  rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem basis_expansion (b : Basis G ℂ V) (x : V) :
    (∑ i ∈ (b.repr x).support, (b.repr x i) • b i) = x := by
  classical
  apply b.repr.injective
  ext i
  rw [map_sum, Finsupp.finsetSum_apply]
  simp_rw [repr_smul_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hi).symm

private theorem mul_coord_ne_zero [Add G] (b : Basis G ℂ V)
    (hmul : ∀ i j, ∃ c : ℂ, c ≠ 0 ∧ b i * b j = c • b (i + j))
    (x y : V) (i j : G) (hi : i ∈ (b.repr x).support) (hj : j ∈ (b.repr y).support)
    (hu : ∀ a ∈ (b.repr x).support, ∀ d ∈ (b.repr y).support,
      a + d = i + j → a = i ∧ d = j) : b.repr (x * y) (i + j) ≠ 0 := by
  classical
  let term (a d : G) : ℂ := b.repr ((b.repr x a) • ((b.repr y d) • (b a * b d))) (i + j)
  have hsum : b.repr (x * y) (i + j) =
      ∑ a ∈ (b.repr x).support, ∑ d ∈ (b.repr y).support, term a d := by
    calc
      _ = b.repr ((∑ a ∈ (b.repr x).support, (b.repr x a) • b a) *
          (∑ d ∈ (b.repr y).support, (b.repr y d) • b d)) (i + j) := by
            rw [basis_expansion b x, basis_expansion b y]
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, Finsupp.finsetSum_apply, term, smul_smul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        rw [mul_comm (b.repr y d) (b.repr x a)]
  have hoff (a d : G) (h : a + d ≠ i + j) : term a d = 0 := by
    obtain ⟨c, _, hc⟩ := hmul a d
    simp only [term, hc, smul_smul, repr_smul_monomial]
    exact Finsupp.single_eq_of_ne (Ne.symm h)
  rw [hsum, Finset.sum_eq_single_of_mem i hi, Finset.sum_eq_single_of_mem j hj]
  · obtain ⟨c, hcz, hc⟩ := hmul i j
    simp only [term, hc, smul_smul, repr_smul_monomial, Finsupp.single_eq_same]
    exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 hi) (Finsupp.mem_support_iff.1 hj)) hcz
  · intro d hd hne
    exact hoff i d fun he => hne (hu i hi d hd he).2
  · intro a ha hne
    exact Finset.sum_eq_zero fun d hd => hoff a d fun he => hne (hu a ha d hd he).1

private theorem nonzero_product_monomial_factors
    [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G]
    (b : Basis G ℂ V)
    (hmul : ∀ i j, ∃ c : ℂ, c ≠ 0 ∧ b i * b j = c • b (i + j))
    {x y : V} {g : G} {c : ℂ} (hc : c ≠ 0) (hxy : x * y = c • b g) :
    (∃ (i : G) (d : ℂ), x = d • b i) ∧ (∃ (j : G) (d : ℂ), y = d • b j) := by
  classical
  have hprod : x * y ≠ 0 := by
    intro hz
    have hcoord := congrArg (fun z : V => b.repr z g) (hxy.symm.trans hz)
    simp [hc] at hcoord
  have sx : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.2
    (fun h => hprod (by simp [b.repr.injective (h.trans (map_zero _).symm)]))
  have sy : (b.repr y).support.Nonempty := Finsupp.support_nonempty_iff.2
    (fun h => hprod (by simp [b.repr.injective (h.trans (map_zero _).symm)]))
  let xmin := (b.repr x).support.min' sx
  let ymin := (b.repr y).support.min' sy
  let xmax := (b.repr x).support.max' sx
  let ymax := (b.repr y).support.max' sy
  have hx₀ : xmin ∈ (b.repr x).support := Finset.min'_mem _ sx
  have hy₀ : ymin ∈ (b.repr y).support := Finset.min'_mem _ sy
  have hx₁ : xmax ∈ (b.repr x).support := Finset.max'_mem _ sx
  have hy₁ : ymax ∈ (b.repr y).support := Finset.max'_mem _ sy
  have hxmin : ∀ a ∈ (b.repr x).support, xmin ≤ a := fun a ha => Finset.min'_le _ a ha
  have hymin : ∀ a ∈ (b.repr y).support, ymin ≤ a := fun a ha => Finset.min'_le _ a ha
  have hxmax : ∀ a ∈ (b.repr x).support, a ≤ xmax := fun a ha => Finset.le_max' _ a ha
  have hymax : ∀ a ∈ (b.repr y).support, a ≤ ymax := fun a ha => Finset.le_max' _ a ha
  have lower : b.repr (x * y) (xmin + ymin) ≠ 0 :=
    mul_coord_ne_zero b hmul x y xmin ymin hx₀ hy₀ fun a ha d hd eq =>
      ⟨(le_of_not_gt fun ha' =>
        (ne_of_lt (add_lt_add_of_lt_of_le ha' (hymin d hd))) eq.symm).antisymm (hxmin a ha),
       (le_of_not_gt fun hd' =>
        (ne_of_lt (add_lt_add_of_le_of_lt (hxmin a ha) hd')) eq.symm).antisymm (hymin d hd)⟩
  have upper : b.repr (x * y) (xmax + ymax) ≠ 0 :=
    mul_coord_ne_zero b hmul x y xmax ymax hx₁ hy₁ fun a ha d hd eq =>
      ⟨(hxmax a ha).antisymm (le_of_not_gt fun ha' =>
        (ne_of_lt (add_lt_add_of_lt_of_le ha' (hymax d hd))) eq),
       (hymax d hd).antisymm (le_of_not_gt fun hd' =>
        (ne_of_lt (add_lt_add_of_le_of_lt (hxmax a ha) hd')) eq)⟩
  have eqg (k : G) (hk : b.repr (x * y) k ≠ 0) : k = g := by
    by_contra h
    exact hk (by rw [hxy, repr_smul_monomial, Finsupp.single_eq_of_ne h])
  have hsame : xmin + ymin = xmax + ymax := (eqg _ lower).trans (eqg _ upper).symm
  have hx : xmin = xmax := (hxmin _ hx₁).antisymm (le_of_not_gt fun h =>
    (ne_of_lt (add_lt_add_of_lt_of_le h (hymin _ hy₁))) hsame)
  have hy : ymin = ymax := (hymin _ hy₁).antisymm (le_of_not_gt fun h =>
    (ne_of_lt (add_lt_add_of_le_of_lt (hxmin _ hx₁) h)) hsame)
  have one_coord (v : V) (i : G) (hh : ∀ a ∈ (b.repr v).support, a = i) :
      v = (b.repr v i) • b i := by
    apply b.repr.injective
    rw [repr_smul_monomial]
    ext j
    by_cases h : j = i
    · subst j
      simp
    · rw [Finsupp.single_eq_of_ne h]
      exact Finsupp.notMem_support_iff.1 fun hj => h (hh j hj)
  exact ⟨⟨xmin, _, one_coord x xmin fun a ha => (hxmax a ha).trans_eq hx.symm |>.antisymm
      (hxmin a ha)⟩,
    ⟨ymin, _, one_coord y ymin fun a ha => (hymax a ha).trans_eq hy.symm |>.antisymm
      (hymin a ha)⟩⟩

end Support

end WeylProof

open scoped TensorProduct

namespace WeylProof

open OMA.S_mo_357671

private noncomputable def tensorBasis {G A : Type*} [Ring A] [Algebra ℂ A]
    (b : Basis G ℂ A) : Basis (G ×ₗ G) ℂ (A ⊗[ℂ] A) :=
  (b.tensorProduct b).reindex toLex

private theorem tensorBasis_apply {G A : Type*} [Ring A] [Algebra ℂ A]
    (b : Basis G ℂ A) (i : G ×ₗ G) :
    tensorBasis b i = b (ofLex i).1 ⊗ₜ[ℂ] b (ofLex i).2 := by
  rw [tensorBasis, Basis.reindex_apply, Basis.tensorProduct_apply']
  rfl

private theorem tensorBasis_mul {G A : Type*} [Add G] [Ring A] [Algebra ℂ A]
    (b : Basis G ℂ A) (hmul : ∀ i j, ∃ c : ℂ, c ≠ 0 ∧ b i * b j = c • b (i + j))
    (i j : G ×ₗ G) :
    ∃ c : ℂ, c ≠ 0 ∧ tensorBasis b i * tensorBasis b j = c • tensorBasis b (i + j) := by
  obtain ⟨u, hu, he₁⟩ := hmul (ofLex i).1 (ofLex j).1
  obtain ⟨v, hv, he₂⟩ := hmul (ofLex i).2 (ofLex j).2
  refine ⟨u * v, mul_ne_zero hu hv, ?_⟩
  simp only [tensorBasis_apply, Algebra.TensorProduct.tmul_mul_tmul, ofLex_add, Prod.fst_add,
    Prod.snd_add, he₁, he₂, TensorProduct.smul_tmul_smul]

private theorem factors_of_group_like {G A : Type*}
    [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G] [Ring A] [Algebra ℂ A]
    (b : Basis G ℂ A) (hmul : ∀ i j, ∃ c : ℂ, c ≠ 0 ∧ b i * b j = c • b (i + j))
    (δ : A →ₐ[ℂ] A ⊗[ℂ] A) {s : ℂ} (hs : s ≠ 0) {i j : G}
    (hδ : δ (s • (b i * b j)) = (s • (b i * b j)) ⊗ₜ[ℂ] (s • (b i * b j))) :
    (∃ (r : G ×ₗ G) (c : ℂ), δ (b i) = c • tensorBasis b r) ∧
      (∃ (r : G ×ₗ G) (c : ℂ), δ (b j) = c • tensorBasis b r) := by
  obtain ⟨c, hc, hbi⟩ := hmul i j
  have hscaled : s • (δ (b i) * δ (b j)) = ((s * c) * (s * c)) •
      tensorBasis b (toLex (i + j, i + j)) := by
    calc
      _ = δ (s • (b i * b j)) := by simp
      _ = _ := by
        rw [hδ, hbi, smul_smul, TensorProduct.smul_tmul_smul, tensorBasis_apply]
        rfl
  have hplain : δ (b i) * δ (b j) = (s⁻¹ * ((s * c) * (s * c))) •
      tensorBasis b (toLex (i + j, i + j)) := by
    have h := congrArg (fun z : A ⊗[ℂ] A => s⁻¹ • z) hscaled
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using h
  exact nonzero_product_monomial_factors (tensorBasis b) (tensorBasis_mul b hmul)
    (mul_ne_zero (inv_ne_zero hs) (mul_ne_zero (mul_ne_zero hs hc) (mul_ne_zero hs hc))) hplain

private theorem two_terms_card_support {G V : Type*} [Ring V] [Algebra ℂ V]
    (b : Basis G ℂ V) (a d : G) (c e : ℂ) :
    ((b.repr (c • b a + e • b d)).support.card) ≤ 2 := by
  classical
  rw [map_add, repr_smul_monomial, repr_smul_monomial]
  have h : ((Finsupp.single a c) + (Finsupp.single d e)).support ⊆ {a, d} := by
    intro i hi
    rcases Finset.mem_union.1 (Finsupp.support_add hi) with hi | hi
    · exact Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset hi)))
    · exact Finset.mem_insert.2 (.inr (Finsupp.support_single_subset hi))
  exact (Finset.card_le_card h).trans (by simpa using Finset.card_insert_le a ({d} : Finset G))

private theorem no_extension {Z : Type} [AddCommMonoid Z] [One Z] [NeZero (1 : Z)]
    [LinearOrder Z] [IsOrderedCancelAddMonoid Z] (toInt : Z → ℤ) : NoCoproduct toInt := by
  intro q hq _ A _ _ b hb
  dsimp only
  intro h
  rcases h with ⟨δ, hk, hk', he⟩
  classical
  let m₁ : Degree Z := degree 1 0 0 0
  let m₂ : Degree Z := degree 0 1 0 0
  let m₃ : Degree Z := degree 0 0 1 0
  let m₄ : Degree Z := degree 0 0 0 1
  let k := m₂ + m₃
  let cK := q⁻¹ * q ^ commutationExponent toInt m₂ m₃
  have hK : q⁻¹ • (b m₂ * b m₃) = cK • b k := by
    rw [hb.2 m₂ m₃, smul_smul]
  have cKne : cK ≠ 0 := mul_ne_zero (inv_ne_zero hq) (zpow_ne_zero _ hq)
  have hmul (i j : Degree Z) : ∃ c : ℂ, c ≠ 0 ∧ b i * b j = c • b (i + j) :=
    ⟨_, zpow_ne_zero _ hq, hb.2 i j⟩
  obtain ⟨a, ca, hwa⟩ := (factors_of_group_like b hmul δ (inv_ne_zero hq)
    (i := m₄) (j := m₁) hk').2
  obtain ⟨d, cd, hwd⟩ := (factors_of_group_like b hmul δ (inv_ne_zero hq)
    (i := m₂) (j := m₃) hk).1
  let g₁ : Degree Z ×ₗ Degree Z := toLex (m₁, 0)
  let g₂ : Degree Z ×ₗ Degree Z := toLex (m₂, 0)
  let g₃ : Degree Z ×ₗ Degree Z := toLex (k, m₁)
  let g₄ : Degree Z ×ₗ Degree Z := toLex (k, m₂)
  have hm₁ : m₁ ≠ 0 := fun hh => one_ne_zero
    (show (1 : Z) = 0 from congrArg (fun x : Degree Z => (ofLex x).1) hh)
  have hm₂ : m₂ ≠ 0 := fun hh => one_ne_zero
    (show (1 : Z) = 0 from congrArg (fun x : Degree Z => (ofLex (ofLex x).2).1) hh)
  have hm₁₂ : m₁ ≠ m₂ := fun hh => one_ne_zero
    (show (1 : Z) = 0 from congrArg (fun x : Degree Z => (ofLex x).1) hh)
  have h₁₂ : g₁ ≠ g₂ := fun hh => hm₁₂ (congrArg (fun x => (ofLex x).1) hh)
  have h₁₃ : g₁ ≠ g₃ := fun hh => hm₁ (congrArg (fun x => (ofLex x).2) hh).symm
  have h₁₄ : g₁ ≠ g₄ := fun hh => hm₂ (congrArg (fun x => (ofLex x).2) hh).symm
  have h₂₃ : g₂ ≠ g₃ := fun hh => hm₁ (congrArg (fun x => (ofLex x).2) hh).symm
  have h₂₄ : g₂ ≠ g₄ := fun hh => hm₂ (congrArg (fun x => (ofLex x).2) hh).symm
  have h₃₄ : g₃ ≠ g₄ := fun hh => hm₁₂ (congrArg (fun x => (ofLex x).2) hh)
  let B := tensorBasis b
  let z := δ (b m₁ + b m₂)
  have hz : z = B g₁ + B g₂ + (cK • B g₃ + cK • B g₄) := by
    change δ (b m₁ + b m₂) = _
    change δ (b m₁ + b m₂) = (b m₁ + b m₂) ⊗ₜ[ℂ] (1 : A) +
      (q⁻¹ • (b m₂ * b m₃)) ⊗ₜ[ℂ] (b m₁ + b m₂) at he
    rw [he, hK, ← hb.1]
    simp only [B, g₁, g₂, g₃, g₄, tensorBasis_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul']
    rfl
  have hzrepr : B.repr z = Finsupp.single g₁ 1 + Finsupp.single g₂ 1 +
      (Finsupp.single g₃ cK + Finsupp.single g₄ cK) := by
    simp only [hz, map_add, Basis.repr_self, repr_smul_monomial]
  have hmem₁ : g₁ ∈ (B.repr z).support := by
    rw [Finsupp.mem_support_iff, hzrepr]
    simp [h₁₂, h₁₃, h₁₄]
  have hmem₂ : g₂ ∈ (B.repr z).support := by
    rw [Finsupp.mem_support_iff, hzrepr]
    simp [Ne.symm h₁₂, h₂₃, h₂₄]
  have hmem₃ : g₃ ∈ (B.repr z).support := by
    rw [Finsupp.mem_support_iff, hzrepr]
    simp [Ne.symm h₁₃, Ne.symm h₂₃, h₃₄, cKne]
  have hthree : ({g₁, g₂, g₃} : Finset (Degree Z ×ₗ Degree Z)) ⊆ (B.repr z).support := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    exacts [hmem₁, hmem₂, hmem₃]
  have hlow : 3 ≤ (B.repr z).support.card := by
    simpa [Finset.card_insert_of_notMem, h₁₂, h₁₃, h₂₃] using Finset.card_le_card hthree
  have hhigh : (B.repr z).support.card ≤ 2 := by
    have hsum : z = ca • B a + cd • B d := by
      change δ (b m₁ + b m₂) = _
      rw [map_add, hwa, hwd]
    rw [hsum]
    exact two_terms_card_support B a d ca cd
  omega

end WeylProof


theorem OMA.solution : type_of% @OMA.S_mo_357671.main :=
  ⟨WeylProof.no_extension _, WeylProof.no_extension _⟩
