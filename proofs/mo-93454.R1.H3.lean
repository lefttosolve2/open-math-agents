import OMAReductions.R_mo_93454_R1

-- Credit: @dywsy21

/-!
For two factors we use highest weights and the open orbit of the triangular
groups on rectangular matrices. We work directly with the multilinear
pairing, so no polynomial realization or classification theorem is needed.

* For each input factor, evaluate all intertwiners simultaneously, leaving
  the other inputs arbitrary. The image is a finite-dimensional space
  stable under the special unitary group. Scalar homogeneity extends this
  to the unitary group, and differentiation gives every matrix unit.
* A minimal support argument gives a nonzero input on which all upper
  triangular units act on the outputs by scalars. Thus every intertwiner
  sends the same cyclic pure tensor to a highest weight vector.
* The upper triangular directions at the rectangular identity include
  every coordinate covector. Symmetry and induction on the number of
  replaced slots show that one evaluation determines the whole output.

For four factors, the same matrix units prove irreducibility in degree one.
In degree three we insert an alternating two-tensor in each factor and
symmetrize the slots. Two choices give independent intertwiners.
-/

open OMA.S_mo_93454
open Finset Function
open scoped Topology Matrix Matrix.Norms.Operator

namespace CubicAndCauchy

section Contractions

variable {I : Type} [Fintype I] {m : ℕ}

/-- Pair a tensor with a list of covectors. -/
noncomputable def pair (T : (Fin m → I) → ℂ) (u : Fin m → I → ℂ) : ℂ :=
  ∑ a, (∏ k, u k (a k)) * T a

lemma pair_add (T T' : (Fin m → I) → ℂ) (u : Fin m → I → ℂ) :
    pair (T + T') u = pair T u + pair T' u := by
  simp [pair, mul_add, sum_add_distrib]

lemma pair_smul (c : ℂ) (T : (Fin m → I) → ℂ) (u : Fin m → I → ℂ) :
    pair (c • T) u = c * pair T u := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma pair_basis [DecidableEq I] (T : (Fin m → I) → ℂ) (a : Fin m → I) :
    pair T (fun k => Pi.single (a k) 1) = T a := by
  unfold pair
  rw [sum_eq_single a]
  · simp
  · intro b _ h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ k) (by simp [hk]), zero_mul]
  · simp

lemma pair_slot_formula (T : (Fin m → I) → ℂ) (u : Fin m → I → ℂ)
    (k : Fin m) (v : I → ℂ) :
    pair T (update u k v) =
      ∑ a, ((∏ j ∈ univ.erase k, u j (a j)) * v (a k)) * T a := by
  unfold pair
  refine sum_congr rfl fun a _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ k), update_self]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

noncomputable def slot (T : (Fin m → I) → ℂ) (u : Fin m → I → ℂ)
    (k : Fin m) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun v := pair T (update u k v)
  map_add' v w := by
    simp only [pair_slot_formula, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' c v := by
    simp only [pair_slot_formula, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring

lemma pair_deriv (T : (Fin m → I) → ℂ) (v : ℝ → Fin m → I → ℂ)
    (w : Fin m → I → ℂ) (hv : ∀ k a, HasDerivAt (fun t => v t k a) (w k a) 0) :
    HasDerivAt (fun t => pair T (v t)) (∑ k, slot T (v 0) k (w k)) 0 := by
  have he : (∑ k, slot T (v 0) k (w k)) =
      ∑ a : Fin m → I, (∑ k, (∏ j ∈ univ.erase k, v 0 j (a j)) • w k (a k)) * T a := by
    simp only [slot, LinearMap.coe_mk, AddHom.coe_mk, pair_slot_formula, smul_eq_mul, sum_mul]
    rw [sum_comm]
  rw [he]
  unfold pair
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.mul_const ?_ (T a)
  exact HasDerivAt.fun_finsetProd (f := fun k t => v t k (a k)) fun k _ => hv k _

lemma pair_rescale (T : (Fin m → I) → ℂ) (u : Fin m → I → ℂ) (c : ℂ) :
    pair T (fun k => c • u k) = c ^ m * pair T u := by
  simp [pair, prod_mul_distrib, mul_sum, mul_assoc]

end Contractions

section Action

variable {S m : ℕ} {N : Fin S → ℕ}

lemma pair_perm (T : SymPower N m) (u : Fin m → MultiIdx N → ℂ) (σ : Equiv.Perm (Fin m)) :
    pair T.val (fun k => u (σ k)) = pair T.val u := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (MultiIdx N))) _ _ fun b => ?_
  change (∏ k, u (σ k) (b k)) * T.val b =
    (∏ k, u k (b (σ⁻¹ k))) * T.val (fun k => b (σ⁻¹ k))
  have hb : T.val (fun k => b (σ⁻¹ k)) = T.val b := congrFun (T.property σ⁻¹) b
  rw [hb]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun k => by simp

lemma pair_slot_eq (T : SymPower N m) (u : Fin m → MultiIdx N → ℂ)
    (j k : Fin m) (h : u j = u k) (v : MultiIdx N → ℂ) :
    slot T.val u j v = slot T.val u k v := by
  change pair _ _ = pair _ _
  rw [← pair_perm T (update u j v) (Equiv.swap j k)]
  congr 1
  funext l
  by_cases hlk : l = k
  · simp [hlk]
  by_cases hlj : l = j
  · subst l
    simp [hlk, Ne.symm hlk, h]
  simp [Equiv.swap_apply_of_ne_of_ne hlj hlk, hlj, hlk]

/-- Pull a covector back by a matrix in just the indicated factor. -/
noncomputable def pull (i : Fin S) (u : MultiIdx N → ℂ) :
    Matrix (Fin (N i)) (Fin (N i)) ℂ →ₗ[ℂ] (MultiIdx N → ℂ) where
  toFun A b := ∑ a, u (update b i a) * A a (b i)
  map_add' A B := by ext b; simp [mul_add, sum_add_distrib]
  map_smul' c A := by
    ext b
    simp only [Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma pull_one (i : Fin S) (u : MultiIdx N → ℂ) : pull i u 1 = u := by
  ext b
  simp [pull, Matrix.one_apply]

lemma pull_single (i : Fin S) (u : MultiIdx N → ℂ) (p q : Fin (N i)) (b : MultiIdx N) :
    pull i u (Matrix.single p q 1) b = if b i = q then u (update b i p) else 0 := by
  by_cases h : b i = q
  · simp [pull, Matrix.single_apply, h]
  · simp [pull, h, Ne.symm h]

lemma pull_factor (i : Fin S) (g : SU (N i)) (u : MultiIdx N → ℂ) (b : MultiIdx N) :
    (∑ a : MultiIdx N, u a * (∏ j, ((Pi.mulSingle i g : ProductSU N) j).1.1 (a j) (b j))) =
      pull i u g.1.1 b := by
  let e : Fin (N i) ↪ MultiIdx N := ⟨fun a => update b i a, fun a a' h => by
    simpa using congrFun h i⟩
  rw [← sum_subset (subset_univ (univ.map e)) (by
    intro a _ ha
    have h : ∃ j, j ≠ i ∧ a j ≠ b j := by
      by_contra! hn
      apply ha
      refine mem_map.mpr ⟨a i, mem_univ _, ?_⟩
      change update b i (a i) = a
      exact update_eq_iff.mpr ⟨rfl, fun j hj => (hn j hj).symm⟩
    obtain ⟨j, hj, hd⟩ := h
    rw [prod_eq_zero (mem_univ j) (by
      rw [Pi.mulSingle_eq_of_ne hj]
      change (1 : Matrix _ _ ℂ) _ _ = 0
      simp [hd]), mul_zero]), sum_map]
  refine sum_congr rfl fun a _ => ?_
  change u (update b i a) * (∏ j, ((Pi.mulSingle i g : ProductSU N) j).1.1
    (update b i a j) (b j)) = u (update b i a) * g.1.1 a (b i)
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj]
    rw [update_of_ne hj]
    exact Matrix.one_apply_eq _
  · simp

lemma pair_factor (i : Fin S) (g : SU (N i)) (T : TensorPower N m)
    (u : Fin m → MultiIdx N → ℂ) :
    pair (tensorRep N m (Pi.mulSingle i g) T) u =
      pair T (fun k => pull i (u k) g.1.1) := by
  simp only [pair, tensorRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← pull_factor, Fintype.prod_sum, sum_mul]

end Action

section Infinitesimal

/- We use the Lie algebra action only on the tensor power. We do not assume
   continuity or differentiability of any of the given representations. -/

set_option maxHeartbeats 700000 in
lemma unitary_phase {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (c : ℂ) (g : SU n), U = c • g.1.1 := by
  have hd := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hd0 : U.det ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det⁻¹ hn
  have hnz : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hz, norm_inv, hd, inv_one]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnz]; norm_num)
  have hunit : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnz]
    norm_num
  have hu : z • U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul,
      Matrix.smul_mul z U (star z • star U), Matrix.mul_smul U (star z) (star U),
      smul_smul, hunit, one_smul, hU.2]
  have hdet : (z • U).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ hd0]
  exact ⟨z⁻¹, ⟨⟨z • U, hu⟩, hdet⟩, (inv_smul_smul₀ hz0 U).symm⟩

lemma complexify {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ A, star A = -A → A ∈ W) (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ W := by
  have h₁ : A - star A ∈ W := h _ (by rw [star_sub, star_star, neg_sub])
  have h₂ : Complex.I • (A + star A) ∈ W := by
    apply h
    rw [star_smul, star_add, star_star, Complex.star_def, Complex.conj_I, neg_smul, add_comm]
  have h₃ := W.sub_mem h₁ (W.smul_mem Complex.I h₂)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, sub_add_add_cancel,
    ← two_smul ℂ A] at h₃
  simpa using W.smul_mem (2 : ℂ)⁻¹ h₃

variable {S m : ℕ} {N : Fin S → ℕ}

/-- Infinitesimal substitution of a matrix in all the slots of a tensor. -/
noncomputable def infinitesimal (i : Fin S) (T : TensorPower N m)
    (u : Fin m → MultiIdx N → ℂ) : Matrix (Fin (N i)) (Fin (N i)) ℂ →ₗ[ℂ] ℂ :=
  ∑ k, (slot T u k).comp (pull i (u k))

lemma infinitesimal_apply (i : Fin S) (T : TensorPower N m) (u : Fin m → MultiIdx N → ℂ)
    (A : Matrix (Fin (N i)) (Fin (N i)) ℂ) :
    infinitesimal i T u A = ∑ k, slot T u k (pull i (u k) A) := by
  simp [infinitesimal, LinearMap.sum_apply]

lemma pair_exp (i : Fin S) (A : Matrix (Fin (N i)) (Fin (N i)) ℂ) (T : TensorPower N m)
    (u : Fin m → MultiIdx N → ℂ) :
    HasDerivAt (fun t : ℝ => pair T (fun k => pull i (u k) (NormedSpace.exp (t • A))))
      (infinitesimal i T u A) 0 := by
  have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using! hasDerivAt_exp_smul_const A (0 : ℝ)
  have ha : ∀ k b, HasDerivAt
      (fun t : ℝ => pull i (u k) (NormedSpace.exp (t • A)) b) (pull i (u k) A b) 0 := by
    intro k b
    let L := (((LinearMap.proj b).comp (pull i (u k))).restrictScalars ℝ).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt 0 he
  simpa only [zero_smul, NormedSpace.exp_zero, pull_one, infinitesimal_apply] using
    pair_deriv T (fun t k => pull i (u k) (NormedSpace.exp (t • A)))
      (fun k => pull i (u k) A) ha

variable {X Z : Type} [AddCommGroup X] [Module ℂ X]

noncomputable def family (V : X →ₗ[ℂ] (Z → TensorPower N m)) :
    X →ₗ[ℂ] (Z → (Fin m → MultiIdx N → ℂ) → ℂ) where
  toFun x z u := pair (V x z) u
  map_add' x y := by ext z u; simp only [map_add, Pi.add_apply, pair_add]
  map_smul' c x := by
    ext z u
    simp only [map_smul, Pi.smul_apply, pair_smul, RingHom.id_apply, smul_eq_mul]

def Stable (i : Fin S) (V : X →ₗ[ℂ] (Z → TensorPower N m)) : Prop :=
  ∀ (g : SU (N i)) (x : X), ∃ y, ∀ z, V y z = tensorRep N m (Pi.mulSingle i g) (V x z)

lemma unitary_mem (i : Fin S) (hi : 0 < N i) (V : X →ₗ[ℂ] (Z → TensorPower N m))
    (hv : Stable i V) (x : X) (U : Matrix (Fin (N i)) (Fin (N i)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (N i)) ℂ) :
    (fun z u => pair (V x z) (fun k => pull i (u k) U)) ∈ LinearMap.range (family V) := by
  obtain ⟨c, g, rfl⟩ := unitary_phase hi U hU
  obtain ⟨y, hy⟩ := hv g x
  refine ⟨c ^ m • y, ?_⟩
  rw [map_smul]
  funext z u
  change c ^ m * pair (V y z) u = _
  simp only [hy, pair_factor, map_smul, pair_rescale]

/-- Taking a derivative in the closed range of simultaneous evaluations,
then complexifying, gives all matrix units on the outputs at once. -/
lemma lift_infinitesimal [FiniteDimensional ℂ X] (i : Fin S) (hi : 0 < N i)
    (V : X →ₗ[ℂ] (Z → TensorPower N m)) (hv : Stable i V) (x : X)
    (A : Matrix (Fin (N i)) (Fin (N i)) ℂ) :
    ∃ y, ∀ z u, pair (V y z) u = infinitesimal i (V x z) u A := by
  let W := LinearMap.range (family V)
  let D := LinearMap.pi fun z => LinearMap.pi fun u => infinitesimal i (V x z) u
  have hD : A ∈ W.comap D := by
    apply complexify
    intro B hB
    let f := fun (t : ℝ) (z : Z) (u : Fin m → MultiIdx N → ℂ) =>
      pair (V x z) (fun k => pull i (u k) (NormedSpace.exp (t • B)))
    have hf : ∀ t, f t ∈ W := by
      intro t
      apply unitary_mem i hi V hv x
      have hstar : (t • B)ᴴ = -(t • B) := by
        rw [← Matrix.star_eq_conjTranspose, star_smul, star_trivial, hB, smul_neg]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
        hstar, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) (𝓝[≠] 0) (𝓝 (D B)) := by
      refine tendsto_pi_nhds.mpr fun z => tendsto_pi_nhds.mpr fun u => ?_
      exact (pair_exp i B (V x z) u).tendsto_slope_zero
    exact W.closed_of_finiteDimensional.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun t => W.smul_of_tower_mem _ (W.sub_mem (hf _) (hf _)))
  obtain ⟨y, hy⟩ := (show D A ∈ W from hD)
  exact ⟨y, fun z u => congrFun (congrFun hy z) u⟩

end Infinitesimal

section Weights

/-- Among nonzero families of coefficients choose one with minimal downward
closed support. Deleting a maximal coordinate and lowering others kills it. -/
lemma extreme {X Z I : Type} [Fintype I] (V : X → Z → I → ℂ) (w : I → ℕ)
    (hV : ∃ x, V x ≠ 0) :
    ∃ x a, V x ≠ 0 ∧ (∀ z b, V x z b ≠ 0 → w b ≤ w a) ∧
      ∀ y, (∀ z, V y z a = 0) →
        (∀ z b, V y z b ≠ 0 → V x z b ≠ 0 ∨ ∃ c, V x z c ≠ 0 ∧ w b < w c) →
        V y = 0 := by
  classical
  let down := fun x => univ.filter fun b => ∃ z c, V x z c ≠ 0 ∧ (b = c ∨ w b < w c)
  have hd : ∀ x b, b ∈ down x ↔ ∃ z c, V x z c ≠ 0 ∧ (b = c ∨ w b < w c) := by
    simp [down]
  have hex : ∃ n, ∃ x, V x ≠ 0 ∧ (down x).card = n := by
    obtain ⟨x, hx⟩ := hV
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hex
  let s := univ.filter fun b => ∃ z, V x z b ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hx
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hz
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, z, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image s w hs
  have hbnd : ∀ z b, V x z b ≠ 0 → w b ≤ w a :=
    fun z b hb => hmax b (mem_filter.mpr ⟨mem_univ _, z, hb⟩)
  refine ⟨x, a, hx, hbnd, ?_⟩
  intro y hya hstep
  by_contra hy
  have hsub : down y ⊆ down x := by
    intro b hb
    obtain ⟨z, c, hc, hbc⟩ := (hd y b).mp hb
    apply (hd x b).mpr
    rcases hstep z c hc with hc' | ⟨d, hd', hcd⟩
    · exact ⟨z, c, hc', hbc⟩
    refine ⟨z, d, hd', Or.inr ?_⟩
    rcases hbc with rfl | hbc
    · exact hcd
    · exact hbc.trans hcd
  have hproper : down y ⊂ down x := by
    refine ⟨hsub, fun h => ?_⟩
    obtain ⟨z, hz⟩ := (mem_filter.mp ha).2
    have hm := h ((hd x a).mpr ⟨z, a, hz, Or.inl rfl⟩)
    obtain ⟨t, c, hc, hac⟩ := (hd y a).mp hm
    rcases hac with rfl | hac
    · exact hc (hya t)
    rcases hstep t c hc with hc' | ⟨d, hd', hcd⟩
    · exact hac.not_ge (hbnd t c hc')
    · exact (hac.trans hcd).not_ge (hbnd t d hd')
  have hm : Nat.find hex ≤ (down y).card := Nat.find_min' hex ⟨y, hy, rfl⟩
  rw [← he] at hm
  exact (card_lt_card hproper).not_ge hm

variable {S m : ℕ} {N : Fin S → ℕ}

lemma pull_basis (i : Fin S) (p q : Fin (N i)) (a : MultiIdx N) :
    pull i (Pi.single a 1) (Matrix.single p q 1) =
      if a i = p then Pi.single (update a i q) 1 else 0 := by
  funext b
  rw [pull_single]
  by_cases hp : a i = p
  · rw [if_pos hp]
    by_cases hq : b i = q
    · rw [if_pos hq]
      have he : update b i p = a ↔ b = update a i q := by
        constructor
        · intro h
          rw [← h, update_idem, ← hq, update_eq_self]
        · intro h
          rw [h, update_idem, ← hp, update_eq_self]
      simp [Pi.single_apply, he]
    · have hn : b ≠ update a i q := fun h => hq (by rw [h, update_self])
      simp [hq, hn]
  · have hn : update b i p ≠ a := fun h => hp (by rw [← h, update_self])
    simp [hp, hn]

lemma slot_basis (T : TensorPower N m) (a : Fin m → MultiIdx N) (k : Fin m) (b : MultiIdx N) :
    slot T (fun j => Pi.single (a j) 1) k (Pi.single b 1) = T (update a k b) := by
  have he : update (fun j => (Pi.single (a j) 1 : MultiIdx N → ℂ)) k (Pi.single b 1) =
      (fun j => Pi.single (update a k b j) 1) := by
    funext j
    by_cases h : j = k <;> simp [h]
  change pair T _ = _
  rw [he, pair_basis]

lemma infinitesimal_basis (i : Fin S) (p q : Fin (N i)) (T : TensorPower N m)
    (a : Fin m → MultiIdx N) :
    infinitesimal i T (fun j => Pi.single (a j) 1) (Matrix.single p q 1) =
      ∑ k, if a k i = p then T (update a k (update (a k) i q)) else 0 := by
  rw [infinitesimal_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [pull_basis]
  split
  · exact slot_basis _ _ _ _
  · exact map_zero _

noncomputable def countAt (i : Fin S) (p : Fin (N i)) (a : Fin m → MultiIdx N) : ℂ :=
  ∑ k, if a k i = p then 1 else 0

lemma diagonal_basis (i : Fin S) (p : Fin (N i)) (T : TensorPower N m)
    (a : Fin m → MultiIdx N) :
    infinitesimal i T (fun j => Pi.single (a j) 1) (Matrix.single p p 1) =
      countAt i p a * T a := by
  rw [infinitesimal_basis, countAt, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : a k i = p
  · subst p
    simp
  · simp [hk]

def weight (i : Fin S) (a : Fin m → MultiIdx N) : ℕ := ∑ k, (a k i).val

lemma higher_input (i : Fin S) (p q : Fin (N i)) (hpq : p < q)
    (T : TensorPower N m) (a : Fin m → MultiIdx N)
    (h : infinitesimal i T (fun j => Pi.single (a j) 1) (Matrix.single p q 1) ≠ 0) :
    ∃ b, T b ≠ 0 ∧ weight i a < weight i b := by
  rw [infinitesimal_basis] at h
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hk
  next he =>
    refine ⟨_, hk, ?_⟩
    unfold weight
    apply sum_lt_sum
    · intro j _
      by_cases hj : j = k
      · subst j
        simpa only [update_self, he] using (show p.val ≤ q.val from hpq.le)
      · simp [hj]
    · refine ⟨k, mem_univ _, ?_⟩
      simpa only [update_self, he] using (show p.val < q.val from hpq)
  next => exact False.elim (hk rfl)

variable {X Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [Nontrivial X]

/-- A single vector works simultaneously for every test in the family,
including every intertwiner. The scalar is also independent of the test. -/
lemma highest (i : Fin S) (hi : 0 < N i)
    (V : X →ₗ[ℂ] (Z → TensorPower N m)) (hv : Stable i V) :
    ∃ x : X, x ≠ 0 ∧ ∀ p q : Fin (N i), p ≤ q → ∃ c : ℂ, ∀ z u,
      infinitesimal i (V x z) u (Matrix.single p q 1) = c * pair (V x z) u := by
  by_cases hV : ∃ x, V x ≠ 0
  · obtain ⟨x, a, hx, hb, he⟩ := extreme V (weight i) hV
    refine ⟨x, fun h => hx (h ▸ map_zero V), ?_⟩
    intro p q hpq
    obtain ⟨y, hy⟩ := lift_infinitesimal i hi V hv x (Matrix.single p q 1)
    have hcoord : ∀ z b, V y z b =
        infinitesimal i (V x z) (fun k => Pi.single (b k) 1) (Matrix.single p q 1) := by
      intro z b
      rw [← hy, pair_basis]
    suffices ∃ c : ℂ, V y = c • V x by
      obtain ⟨c, hc⟩ := this
      refine ⟨c, fun z u => ?_⟩
      rw [← hy, hc, Pi.smul_apply, pair_smul]
    rcases hpq.eq_or_lt with rfl | hpq
    · refine ⟨countAt i p a, ?_⟩
      have hdiag : ∀ z b, V (y - countAt i p a • x) z b =
          (countAt i p b - countAt i p a) * V x z b := by
        intro z b
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hcoord, diagonal_basis, sub_mul]
      have hzero : V (y - countAt i p a • x) = 0 := by
        apply he
        · intro z; simp [hdiag]
        · intro z b h
          exact Or.inl fun hn => h (by rw [hdiag, hn, mul_zero])
      rwa [map_sub, map_smul, sub_eq_zero] at hzero
    · have hs : ∀ z b, V y z b ≠ 0 → ∃ c, V x z c ≠ 0 ∧ weight i b < weight i c := by
        intro z b h
        rw [hcoord] at h
        exact higher_input i p q hpq _ _ h
      refine ⟨0, ?_⟩
      rw [zero_smul]
      apply he
      · intro z
        by_contra h
        obtain ⟨c, hc, hlt⟩ := hs z a h
        exact hlt.not_ge (hb z c hc)
      · exact fun z b h => Or.inr (hs z b h)
  · push Not at hV
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨x, hx, fun p q _ => ⟨0, fun z u => ?_⟩⟩
    rw [hV, zero_mul, infinitesimal_apply]
    simp [slot, pair]

end Weights

section Orbit

lemma pi_sum_single {I : Type} [Fintype I] [DecidableEq I] (x : I → ℂ) :
    (∑ a, x a • Pi.single a (1 : ℂ)) = x := by
  ext a
  simp [Pi.single_apply]

lemma zero_on_basis {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℂ Y]
    (f : (I → ℂ) →ₗ[ℂ] Y) (h : ∀ a, f (Pi.single a 1) = 0) (x : I → ℂ) : f x = 0 := by
  rw [← pi_sum_single x, map_sum]
  simp [h]

variable {S m : ℕ} {N : Fin S → ℕ}

/-- This is the open-orbit argument in multilinear form. At a point where
upper triangular infinitesimal directions span the whole dual, the value
of a symmetric eigenvector determines all its mixed evaluations. -/
lemma vanish (d : MultiIdx N → ℂ)
    (hd : ∀ a : MultiIdx N, ∃ (i : Fin S) (p q : Fin (N i)), p ≤ q ∧
      pull i d (Matrix.single p q 1) = Pi.single a 1)
    (T : SymPower N m)
    (hT : ∀ (i : Fin S) (p q : Fin (N i)), p ≤ q → ∃ c : ℂ, ∀ u,
      infinitesimal i T.val u (Matrix.single p q 1) = c * pair T.val u)
    (h0 : pair T.val (fun _ => d) = 0) : T = 0 := by
  have aux : ∀ (s : Finset (Fin m)) (u : Fin m → MultiIdx N → ℂ),
      (∀ j, j ∉ s → u j = d) → pair T.val u = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      rw [show u = fun _ => d from funext fun j => hu j (notMem_empty _)]
      exact h0
    | @insert k s hk ih =>
      intro v hv
      let u := update v k d
      have hu : ∀ j, j ∉ s → u j = d := by
        intro j hj
        by_cases hjk : j = k
        · simp [u, hjk]
        · rw [show u j = v j from update_of_ne hjk _ _, hv j (by simp [hjk, hj])]
      have hslot : ∀ a, slot T.val u k (Pi.single a 1) = 0 := by
        intro a
        obtain ⟨i, p, q, hpq, ha⟩ := hd a
        obtain ⟨c, hc⟩ := hT i p q hpq
        have hsum := hc u
        rw [infinitesimal_apply, ih u hu, mul_zero] at hsum
        let r := univ.filter fun j => j ∉ s
        have hcount : (r.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)
        apply (mul_eq_zero.mp (show
          (r.card : ℂ) * slot T.val u k (Pi.single a 1) = 0 from ?_)).resolve_left hcount
        rw [← nsmul_eq_mul, ← sum_const, sum_filter]
        refine Eq.trans (sum_congr rfl ?_) hsum
        intro j _
        by_cases hj : j ∈ s
        · rw [if_neg (not_not.mpr hj)]
          symm
          apply ih
          intro l hl
          rw [update_of_ne (show l ≠ j from fun e => hl (e.symm ▸ hj)), hu l hl]
        · rw [if_pos hj, hu j hj, ha]
          exact pair_slot_eq T u k j ((hu k hk).trans (hu j hj).symm) _
      have h := zero_on_basis (slot T.val u k) hslot (v k)
      change pair T.val (update (update v k d) k (v k)) = 0 at h
      simpa using h
  apply Subtype.ext
  funext a
  exact (pair_basis T.val a).symm.trans (aux univ _ fun j hj => (hj (mem_univ j)).elim)

variable {P : Fin 2 → ℕ}

noncomputable def rectangular (P : Fin 2 → ℕ) (a : MultiIdx P) : ℂ :=
  if (a 0).val = (a 1).val then 1 else 0

/-- For a coordinate below the diagonal, act on the row index.
Above the diagonal, act on the column index. -/
lemma rectangular_span (a : MultiIdx P) :
    ∃ (i : Fin 2) (p q : Fin (P i)), p ≤ q ∧
      pull i (rectangular P) (Matrix.single p q 1) = Pi.single a 1 := by
  have hab : ∀ b : MultiIdx P, b = a ↔ b 0 = a 0 ∧ b 1 = a 1 := by
    intro b
    rw [funext_iff, Fin.forall_fin_two]
  rcases le_total (a 1).val (a 0).val with h | h
  · let p : Fin (P 0) := ⟨(a 1).val, lt_of_le_of_lt h (a 0).isLt⟩
    refine ⟨0, p, a 0, h, ?_⟩
    funext b
    simp only [pull_single, rectangular, update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      p, Pi.single_apply, hab, ← ite_and, Fin.ext_iff]
    simp [eq_comm]
  · let p : Fin (P 1) := ⟨(a 0).val, lt_of_le_of_lt h (a 1).isLt⟩
    refine ⟨1, p, a 1, h, ?_⟩
    funext b
    simp only [pull_single, rectangular, update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      p, Pi.single_apply, hab, ← ite_and, Fin.ext_iff]
    simp [and_comm]

end Orbit

section External

variable {S m : ℕ} {N d : Fin S → ℕ}

abbrev Factors (d : Fin S → ℕ) := ∀ i, Fin (d i) → ℂ

noncomputable def box (x : Factors d) (a : MultiIdx d) : ℂ := ∏ i, x i (a i)

lemma box_basis (a : MultiIdx d) : box (fun i => Pi.single (a i) 1) = Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · subst b; simp [box]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Pi.single_eq_of_ne h]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

lemma box_update (w : Factors d) (i : Fin S) (x : Fin (d i) → ℂ) (a : MultiIdx d) :
    box (update w i x) a = (∏ j ∈ univ.erase i, w j (a j)) * x (a i) := by
  unfold box
  rw [← prod_erase_mul _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

noncomputable def boxIn (w : Factors d) (i : Fin S) :
    (Fin (d i) → ℂ) →ₗ[ℂ] (MultiIdx d → ℂ) where
  toFun x := box (update w i x)
  map_add' x y := by ext a; simp [box_update, mul_add]
  map_smul' c x := by
    ext a
    simp only [box_update, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact mul_left_comm _ _ _

variable (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))

lemma prodRep_box (g : ProductSU N) (x : Factors d) :
    prodRep ρ g (box x) = box (fun i => ρ i (g i) (x i)) := by
  funext a
  have hf : ∀ i, ρ i (g i) (x i) (a i) =
      ∑ b, ρ i (g i) (Pi.single b 1) (a i) * x i b := by
    intro i
    conv_lhs => rw [← pi_sum_single (x i), map_sum]
    simp [Finset.sum_apply, mul_comm]
  change (∑ b : MultiIdx d, (∏ i, ρ i (g i) (Pi.single (b i) 1) (a i)) * (∏ i, x i (b i))) =
    ∏ i, ρ i (g i) (x i) (a i)
  simp_rw [hf, Fintype.prod_sum, prod_mul_distrib]

lemma prodRep_factor (i : Fin S) (g : SU (N i)) (w : Factors d) (x : Fin (d i) → ℂ) :
    prodRep ρ (Pi.mulSingle i g) (box (update w i x)) = box (update w i (ρ i g x)) := by
  rw [prodRep_box]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

/-- Pure tensors with no zero factor are cyclic in an external product of
irreducibles. This avoids any classification of the input modules. -/
lemma cyclic (hρ : ∀ i, IsIrreducibleRep (ρ i))
    (F : EquivHom (prodRep ρ) (symRep N m)) (v : Factors d) (hv : ∀ i, v i ≠ 0)
    (hF : F.val (box v) = 0) : F = 0 := by
  have haux : ∀ (s : Finset (Fin S)) (w : Factors d),
      (∀ j, j ∉ s → w j = v j) → F.val (box w) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      rwa [show w = v from funext fun j => hw j (notMem_empty _)]
    | @insert i s hi ih =>
      intro w hw
      let L := F.val.comp (boxIn w i)
      have hker : ∀ g x, x ∈ LinearMap.ker L → ρ i g x ∈ LinearMap.ker L := by
        intro g x hx
        change F.val (box (update w i x)) = 0 at hx
        change F.val (box (update w i (ρ i g x))) = 0
        rw [← prodRep_factor, F.property, hx, map_zero]
      have hvi : v i ∈ LinearMap.ker L := by
        change F.val (box (update w i (v i))) = 0
        apply ih
        intro j hj
        by_cases h : j = i
        · subst j; simp
        · rw [update_of_ne h, hw j (by simp [h, hj])]
      have htop := ((hρ i).2 (LinearMap.ker L) hker).resolve_left fun h => hv i (by
        rw [h] at hvi
        exact hvi)
      have hwi : w i ∈ LinearMap.ker L := by rw [htop]; exact Submodule.mem_top
      change F.val (box (update w i (w i))) = 0 at hwi
      simpa using hwi
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply zero_on_basis F.val _ x
  intro a
  rw [← box_basis a]
  exact haux univ _ fun j hj => (hj (mem_univ j)).elim

noncomputable def varying (m : ℕ) (i : Fin S) :
    (Fin (d i) → ℂ) →ₗ[ℂ]
      ((Factors d × EquivHom (prodRep ρ) (symRep N m)) → TensorPower N m) :=
  LinearMap.pi fun z => (SymPower N m).subtype.comp (z.2.val.comp (boxIn z.1 i))

lemma stable_varying (m : ℕ) (i : Fin S) : Stable i (varying ρ m i) := by
  intro g x
  refine ⟨ρ i g x, ?_⟩
  rintro ⟨w, F⟩
  change (F.val (box (update w i (ρ i g x)))).val =
    tensorRep N m (Pi.mulSingle i g) (F.val (box (update w i x))).val
  rw [← prodRep_factor, F.property]
  rfl

noncomputable def evaluateAt (m : ℕ) (v : Factors d) (u : MultiIdx N → ℂ) :
    EquivHom (prodRep ρ) (symRep N m) →ₗ[ℂ] ℂ where
  toFun F := pair (F.val (box v)).val (fun _ => u)
  map_add' _ _ := pair_add _ _ _
  map_smul' _ _ := pair_smul _ _ _

end External

lemma scalar_test {X : Type} [AddCommMonoid X] [Module ℂ X] (L : X →ₗ[ℂ] ℂ)
    (h : ∀ x, L x = 0 → x = 0) : Module.finrank ℂ X ≤ 1 := by
  let _ : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  have hinj : Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    rw [map_sub, he, sub_self]
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

lemma multiplicity_one (N d : Fin 2 → ℕ) (hN : ∀ i, 1 ≤ N i) (m : ℕ)
    (ρ : ∀ i : Fin 2, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    (hρ : ∀ i, IsIrreducibleRep (ρ i)) :
    Module.finrank ℂ (EquivHom (prodRep ρ) (symRep N m)) ≤ 1 := by
  have hX : ∀ i, Nontrivial (Fin (d i) → ℂ) := fun i => (hρ i).1
  choose v hv he using fun i => highest i (hN i) (varying ρ m i) (stable_varying ρ m i)
  let L := evaluateAt ρ m v (rectangular N)
  apply scalar_test L
  intro F hF
  apply cyclic ρ hρ F v hv
  refine vanish (rectangular N) rectangular_span _ ?_ hF
  intro i p q hpq
  obtain ⟨c, hc⟩ := he i p q hpq
  refine ⟨c, fun u => ?_⟩
  have h := hc (v, F) u
  change infinitesimal i (F.val (box (update v i (v i)))).val u (Matrix.single p q 1) =
     c * pair (F.val (box (update v i (v i)))).val u at h
  rwa [update_eq_self] at h

section Natural

noncomputable def standard (n : ℕ) : SU n →* Module.End ℂ (Fin n → ℂ) where
  toFun g := g.1.1.mulVecLin
  map_one' := by
    apply LinearMap.ext
    intro x
    change (1 : Matrix _ _ ℂ) *ᵥ x = x
    exact Matrix.one_mulVec _
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (g.1.1 * h.1.1) *ᵥ x = g.1.1 *ᵥ (h.1.1 *ᵥ x)
    exact (Matrix.mulVec_mulVec _ _ _).symm

variable {S : ℕ} {N : Fin S → ℕ}

noncomputable def natural (N : Fin S → ℕ) : ProductSU N →* Module.End ℂ (MultiIdx N → ℂ) :=
  prodRep (fun i => standard (N i))

lemma natural_apply (g : ProductSU N) (x : MultiIdx N → ℂ) (a : MultiIdx N) :
    natural N g x a = ∑ b : MultiIdx N, (∏ i, (g i).1.1 (a i) (b i)) * x b := by
  change (∑ b, (∏ i, ((g i).1.1 *ᵥ Pi.single (b i) 1) (a i)) * x b) = _
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]

noncomputable def liftOne (W : Submodule ℂ (MultiIdx N → ℂ)) :
    W →ₗ[ℂ] (Unit → TensorPower N 1) where
  toFun x _ a := x.val (a 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma stable_one (W : Submodule ℂ (MultiIdx N → ℂ))
    (hW : ∀ g x, x ∈ W → natural N g x ∈ W) (i : Fin S) :
    Stable i (liftOne W) := by
  intro g x
  let G : ProductSU N := Pi.mulSingle i g
  refine ⟨⟨_, hW G x.val x.property⟩, ?_⟩
  intro z
  funext a
  change natural N G x.val (a 0) =
    ∑ b : Fin 1 → MultiIdx N, (∏ k, ∏ j, (G j).1.1 (a k j) (b k j)) * x.val (b 0)
  rw [natural_apply]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (MultiIdx N)).symm _ _ fun b => ?_
  simp

lemma slice_mem (hN : ∀ j, 0 < N j) (W : Submodule ℂ (MultiIdx N → ℂ))
    (hW : ∀ g x, x ∈ W → natural N g x ∈ W)
    (x : MultiIdx N → ℂ) (hx : x ∈ W) (i : Fin S) (p q : Fin (N i)) :
    (fun a => if a i = p then x (update a i q) else 0) ∈ W := by
  obtain ⟨y, hy⟩ := lift_infinitesimal i (hN i) (liftOne W) (stable_one W hW i)
    ⟨x, hx⟩ (Matrix.single p q 1)
  have he : y.val = (fun a => if a i = p then x (update a i q) else 0) := by
    funext a
    have h := hy () (fun _ => Pi.single a 1)
    rw [pair_basis _ (fun _ => a), infinitesimal_basis i p q _ (fun _ => a)] at h
    simpa [liftOne] using h
  rw [← he]
  exact y.property

/-- Matrix units in distinct factors generate all elementary matrices
on the product basis. -/
lemma irreducible_natural [Nonempty (MultiIdx N)] (hN : ∀ i, 0 < N i) :
    IsIrreducibleRep (natural N) := by
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx0
  have basis : ∀ b : MultiIdx N, Pi.single b (1 : ℂ) ∈ W := by
    intro b
    let mix := fun (s : Finset (Fin S)) (j : Fin S) => if j ∈ s then b j else a j
    have aux : ∀ s : Finset (Fin S), ∃ y ∈ W, y (mix s) ≠ 0 ∧
        ∀ c, y c ≠ 0 → ∀ j ∈ s, c j = b j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨x, hx, ?_, by simp⟩
        simpa [mix] using ha
      | @insert i s hi ih =>
        obtain ⟨y, hy, hmix, hs⟩ := ih
        refine ⟨_, slice_mem hN W hW y hy i (b i) (a i), ?_, ?_⟩
        · have hu : update (mix (insert i s)) i (a i) = mix s := by
            funext j
            by_cases hj : j = i
            · subst j; simp [mix, hi]
            · simp [mix, hj]
          rw [if_pos (show mix (insert i s) i = b i by simp [mix]), hu]
          exact hmix
        · intro c hc j hj
          split at hc
          next he =>
            rcases mem_insert.mp hj with rfl | hj
            · exact he
            · have hj' : j ≠ i := fun hji => hi (hji ▸ hj)
              simpa [hj'] using hs _ hc j hj
          next => exact (hc rfl).elim
    obtain ⟨y, hy, hmix, hs⟩ := aux univ
    have hyb : y b ≠ 0 := by simpa [mix] using hmix
    have he : Pi.single b (1 : ℂ) = (y b)⁻¹ • y := by
      funext c
      by_cases hc : c = b
      · subst c; simp [hyb]
      have hzero : y c = 0 := by
        by_contra hn
        exact hc (funext fun j => hs c hn j (mem_univ j))
      simp [hc, hzero]
    rw [he]
    exact W.smul_mem _ hy
  apply top_unique
  intro y _
  rw [← pi_sum_single y]
  exact W.sum_mem fun b _ => W.smul_mem _ (basis b)

end Natural

section Alternating

abbrev Three := Equiv.Perm (Fin 3)
abbrev binary (s : ℕ) : Fin s → ℕ := fun _ => 2

noncomputable def eps (a b : Fin 2) : ℂ :=
  if a = b then 0 else if a = 0 then 1 else -1

lemma eps_invariant (g : SU 2) (a b : Fin 2) :
    (∑ i, ∑ j, g.1.1 a i * g.1.1 b j * eps i j) = eps a b := by
  have hd : g.1.1.det = 1 := g.property
  rw [Matrix.det_fin_two] at hd
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, eps] <;>
    first | (ring1) | linear_combination hd | linear_combination -hd

def threeEntries : (Fin 3 → Fin 2) ≃ (Fin 2 × Fin 2) × Fin 2 where
  toFun b := ((b 0, b 1), b 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv b := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

noncomputable def insertEps (σ : Three) (x : Fin 2 → ℂ) (a : Fin 3 → Fin 2) : ℂ :=
  x (a (σ 0)) * eps (a (σ 1)) (a (σ 2))

lemma insertEps_equivariant (g : SU 2) (σ : Three) (x : Fin 2 → ℂ) (a : Fin 3 → Fin 2) :
    (∑ b : Fin 3 → Fin 2, (∏ j, g.1.1 (a j) (b j)) * insertEps σ x b) =
      insertEps σ (standard 2 g x) a := by
  change _ = (∑ i, g.1.1 (a (σ 0)) i * x i) * eps (a (σ 1)) (a (σ 2))
  rw [← eps_invariant g (a (σ 1)) (a (σ 2)), sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  let e := (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))).trans threeEntries
  refine Fintype.sum_equiv e _ _ fun b => ?_
  change (∏ j, g.1.1 (a j) (b j)) * (x (b (σ 0)) * eps (b (σ 1)) (b (σ 2))) =
    (g.1.1 (a (σ 0)) (b (σ 0)) * x (b (σ 0))) *
      (g.1.1 (a (σ 1)) (b (σ 1)) * g.1.1 (a (σ 2)) (b (σ 2)) * eps (b (σ 1)) (b (σ 2)))
  rw [← Equiv.prod_comp σ (fun j => g.1.1 (a j) (b j)), Fin.prod_univ_three]
  ring

variable {s : ℕ}

/-- In each factor insert a copy of the determinant tensor into two of
the three positions. The choice of positions may vary between factors. -/
noncomputable def insertAll (r : Fin s → Three) :
    (MultiIdx (binary s) → ℂ) →ₗ[ℂ] TensorPower (binary s) 3 where
  toFun x a := x (fun i => a (r i 0) i) * ∏ i, eps (a (r i 1) i) (a (r i 2) i)
  map_add' x y := by ext a; simp [add_mul]
  map_smul' c x := by ext a; simp [mul_assoc]

lemma insertAll_box (r : Fin s → Three) (x : Factors (binary s))
    (a : Fin 3 → MultiIdx (binary s)) :
    insertAll r (box x) a = ∏ i, insertEps (r i) (x i) (fun j => a j i) := by
  simp only [insertAll, LinearMap.coe_mk, AddHom.coe_mk, box, insertEps, prod_mul_distrib]

def turn (s : ℕ) : (Fin 3 → MultiIdx (binary s)) ≃ (Fin s → Fin 3 → Fin 2) where
  toFun a i j := a j i
  invFun b j i := b i j
  left_inv _ := rfl
  right_inv _ := rfl

lemma insertAll_equivariant_box (r : Fin s → Three) (g : ProductSU (binary s))
    (x : Factors (binary s)) :
    insertAll r (natural (binary s) g (box x)) = tensorRep (binary s) 3 g (insertAll r (box x)) := by
  funext a
  rw [natural, prodRep_box, insertAll_box]
  simp_rw [← insertEps_equivariant, Fintype.prod_sum]
  symm
  change (∑ b : Fin 3 → MultiIdx (binary s),
    (∏ j, ∏ i, (g i).1.1 (a j i) (b j i)) * insertAll r (box x) b) = _
  refine Fintype.sum_equiv (turn s) _ _ fun b => ?_
  rw [prod_comm, insertAll_box, prod_mul_distrib]
  rfl

lemma insertAll_equivariant (r : Fin s → Three) (g : ProductSU (binary s))
    (x : MultiIdx (binary s) → ℂ) :
    insertAll r (natural (binary s) g x) = tensorRep (binary s) 3 g (insertAll r x) := by
  let L := (insertAll r).comp (natural (binary s) g) - (tensorRep (binary s) 3 g).comp (insertAll r)
  apply sub_eq_zero.mp
  apply zero_on_basis L _ x
  intro a
  rw [← box_basis a]
  exact sub_eq_zero.mpr (insertAll_equivariant_box r g _)

noncomputable def symmetrized (r : Fin s → Three) :
    (MultiIdx (binary s) → ℂ) →ₗ[ℂ] TensorPower (binary s) 3 :=
  ∑ σ : Three, insertAll (fun i => σ * r i)

lemma symmetrized_mem (r : Fin s → Three) (x : MultiIdx (binary s) → ℂ) :
    symmetrized r x ∈ SymPower (binary s) 3 := by
  intro τ
  funext a
  simp only [symmetrized, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

noncomputable def cubic (r : Fin s → Three) :
    EquivHom (natural (binary s)) (symRep (binary s) 3) :=
  ⟨(symmetrized r).codRestrict _ (symmetrized_mem r), fun g x => by
    apply Subtype.ext
    change symmetrized r (natural (binary s) g x) = tensorRep (binary s) 3 g (symmetrized r x)
    simp only [symmetrized, LinearMap.sum_apply, map_sum, insertAll_equivariant]⟩

end Alternating

section Witness

lemma sum_three (f : Three → ℂ) :
    (∑ σ, f σ) = f 1 + (f (Equiv.swap 0 1) + (f (Equiv.swap 0 2) +
      (f (Equiv.swap 1 2) + (f (Equiv.swap 0 1 * Equiv.swap 1 2) +
      f (Equiv.swap 1 2 * Equiv.swap 0 1))))) := by
  have hs : (univ : Finset Three) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hs, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]

def parallelSlots : Fin 4 → Three := fun _ => 1

def crossedSlots : Fin 4 → Three := ![1, 1, Equiv.swap 0 1, Equiv.swap 0 1]

def testA : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 0, 0, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

def testB : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]]

lemma cubic_eval (r : Fin 4 → Three) (a : Fin 3 → MultiIdx (binary 4)) :
    ((cubic r).val 1).val a =
      ∑ σ : Three, ∏ i, eps (a (σ (r i 1)) i) (a (σ (r i 2)) i) := by
  change symmetrized r 1 a = _
  simp only [symmetrized, LinearMap.sum_apply, Finset.sum_apply, insertAll, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.one_apply, one_mul, Equiv.Perm.mul_apply]

-- On the constant input vector the two tests separate the two maps.
-- The six products in each computation follow the order in sum_three.
lemma eval_parallel : ((cubic parallelSlots).val 1).val testA = 2 := by
  rw [cubic_eval, sum_three]
  simp only [Fin.prod_univ_four]
  change 1 * (-1) * 1 * (-1) +
    (1 * 0 * 1 * 0 +
    (0 * (-1) * 0 * (-1) +
    ((-1) * 1 * (-1) * 1 +
    ((-1) * 0 * (-1) * 0 +
    (0 * 1 * 0 * 1))))) = 2
  norm_num

lemma eval_crossed_zero : ((cubic crossedSlots).val 1).val testA = 0 := by
  rw [cubic_eval, sum_three]
  simp only [Fin.prod_univ_four]
  change 1 * (-1) * 1 * 0 +
    (1 * 0 * 1 * (-1) +
    (0 * (-1) * (-1) * 0 +
    ((-1) * 1 * 0 * 1 +
    ((-1) * 0 * 0 * (-1) +
    (0 * 1 * (-1) * 1))))) = 0
  norm_num

lemma eval_crossed : ((cubic crossedSlots).val 1).val testB = 1 := by
  rw [cubic_eval, sum_three]
  simp only [Fin.prod_univ_four]
  change 1 * (-1) * 1 * (-1) +
    (1 * 0 * 1 * 0 +
    (0 * (-1) * (-1) * 1 +
    ((-1) * 1 * 0 * (-1) +
    ((-1) * 0 * 0 * 1 +
    (0 * 1 * (-1) * 0))))) = 1
  norm_num

lemma rank_two {V : Type} [AddCommMonoid V] [Module ℂ V] [Module.Finite ℂ V]
    (A B : V) (hB : B ≠ 0) (hA : ∀ c : ℂ, c • B ≠ A) :
    2 ≤ Module.finrank ℂ V := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  have h : LinearIndependent ℂ ![A, B] := linearIndependent_fin2.mpr ⟨hB, hA⟩
  simpa only [Fintype.card_fin] using h.fintype_card_le_finrank

set_option maxHeartbeats 700000 in
lemma cubic_rank :
    2 ≤ Module.finrank ℂ (EquivHom (natural (binary 4)) (symRep (binary 4) 3)) := by
  refine rank_two (cubic parallelSlots) (cubic crossedSlots) ?_ ?_
  · intro h
    have ht := eval_crossed
    rw [h] at ht
    exact zero_ne_one ht
  · intro c h
    have he : ((cubic parallelSlots).val 1).val testA =
        c * ((cubic crossedSlots).val 1).val testA := by rw [← h]; rfl
    rw [eval_parallel, eval_crossed_zero, mul_zero] at he
    norm_num at he

end Witness

section Coordinates

variable {G I Y : Type} [Group G] [Fintype I] [Nonempty I]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

/-- The statement uses a space indexed by Fin d, so transport the action
along an enumeration of the product basis. -/
lemma reindex (ρ : G →* Module.End ℂ (I → ℂ)) (σ : G →* Module.End ℂ Y)
    (hirr : IsIrreducibleRep ρ) (hm : 2 ≤ Module.finrank ℂ (EquivHom ρ σ)) :
    ∃ (d : ℕ) (τ : G →* Module.End ℂ (Fin d → ℂ)),
      IsIrreducibleRep τ ∧ 2 ≤ Module.finrank ℂ (EquivHom τ σ) := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin I)
  let τ := e.symm.conjRingEquiv.toMonoidHom.comp ρ
  have he : ∀ g x, e (τ g x) = ρ g (e x) :=
    fun g x => e.apply_symm_apply _
  refine ⟨Fintype.card I, τ, ?_, ?_⟩
  · refine ⟨e.toEquiv.nontrivial, ?_⟩
    intro W hW
    have stable : ∀ g x, x ∈ W.map e.toLinearMap → ρ g x ∈ W.map e.toLinearMap := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨τ g x, hW g _ hx, he g x⟩
    rcases hirr.2 _ stable with h | h
    · left
      apply bot_unique
      intro x hx
      have hmem : e x ∈ W.map e.toLinearMap := ⟨x, hx, rfl⟩
      rw [h] at hmem
      exact e.injective (hmem.trans (map_zero e).symm)
    · right
      apply top_unique
      intro x _
      have hmem : e x ∈ W.map e.toLinearMap := by rw [h]; exact Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := hmem
      exact e.injective hyx ▸ hy
  · let L : EquivHom ρ σ →ₗ[ℂ] EquivHom τ σ :=
      { toFun := fun F => ⟨F.val.comp e.toLinearMap, fun g x => by
          change F.val (e (τ g x)) = σ g (F.val (e x))
          rw [he, F.property]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Injective L := by
      intro F H h
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact LinearMap.congr_fun (congrArg Subtype.val h) x
    exact hm.trans (LinearMap.finrank_le_finrank_of_injective hinj)

end Coordinates

end CubicAndCauchy

open CubicAndCauchy

theorem OMA.solution : OMA.R_mo_93454_R1.H3 := by
  refine ⟨?_, multiplicity_one⟩
  exact reindex (natural (binary 4)) (symRep (binary 4) 3)
    (irreducible_natural (fun _ => Nat.zero_lt_succ 1)) cubic_rank
