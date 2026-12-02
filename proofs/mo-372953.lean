import OMAStatements.S_mo_372953

/- BooleanRing.lean -/
section

namespace MOLim372953

abbrev SequencePair := (ℕ → ZMod 2) × (ℕ → ZMod 2)

private def disagreement (z : SequencePair) : Set ℕ := {k | z.1 k ≠ z.2 k}

def doubleRing : Subring SequencePair where
  carrier := {z | (disagreement z).Finite}
  zero_mem' := by simp [disagreement]
  one_mem' := by simp [disagreement]
  add_mem' := by
    intro a b ha hb
    change (disagreement (a + b)).Finite
    exact (ha.union hb).subset fun k hk => by
      change a.1 k + b.1 k ≠ a.2 k + b.2 k at hk
      change a.1 k ≠ a.2 k ∨ b.1 k ≠ b.2 k
      by_cases ha' : a.1 k = a.2 k
      · exact Or.inr fun hb' => hk (by rw [ha', hb'])
      · exact Or.inl ha' 
  mul_mem' := by
    intro a b ha hb
    change (disagreement (a * b)).Finite
    exact (ha.union hb).subset fun k hk => by
      change a.1 k * b.1 k ≠ a.2 k * b.2 k at hk
      change a.1 k ≠ a.2 k ∨ b.1 k ≠ b.2 k
      by_cases ha' : a.1 k = a.2 k
      · exact Or.inr fun hb' => hk (by rw [ha', hb'])
      · exact Or.inl ha' 
  neg_mem' := by
    intro a ha
    change (disagreement (-a)).Finite
    exact ha.subset fun k hk h => hk (by change -a.1 k = -a.2 k; rw [h])

abbrev R := ↥doubleRing

theorem finite_diff (x : R) : Set.Finite {k | x.val.1 k ≠ x.val.2 k} := x.property

def leftMask (i : ℕ) : R :=
  ⟨(fun k => if k = i then 0 else 1, 1), by
    change Set.Finite {k | (if k = i then (0 : ZMod 2) else 1) ≠ 1}
    apply (Set.finite_singleton i).subset
    intro k hk
    by_contra h
    have hki : k ≠ i := h
    exact hk (if_neg hki)⟩

def rightMask (i : ℕ) : R :=
  ⟨(1, fun k => if k = i then 0 else 1), by
    change Set.Finite {k | (1 : ZMod 2) ≠ (if k = i then 0 else 1)}
    apply (Set.finite_singleton i).subset
    intro k hk
    by_contra h
    have hki : k ≠ i := h
    exact hk (if_neg hki).symm⟩

@[simp] theorem leftMask_fst (i k : ℕ) :
    (leftMask i).val.1 k = if k = i then 0 else 1 := rfl

@[simp] theorem leftMask_snd (i k : ℕ) : (leftMask i).val.2 k = 1 := rfl

@[simp] theorem rightMask_fst (i k : ℕ) : (rightMask i).val.1 k = 1 := rfl

@[simp] theorem rightMask_snd (i k : ℕ) :
    (rightMask i).val.2 k = if k = i then 0 else 1 := rfl

private theorem bit_idempotent (x : ZMod 2) : x * x = x := by
  fin_cases x
  · exact mul_zero _
  · exact mul_one _

theorem ring_idempotent (x : R) : x * x = x := by
  apply Subtype.ext
  apply Prod.ext <;> funext k <;> exact bit_idempotent _

end MOLim372953

end

/- Coherence.lean -/
section

namespace MOLim372953

private theorem finite_span_identity (s : Finset R) :
    ∃ e ∈ Ideal.span (s : Set R), ∀ a ∈ Ideal.span (s : Set R), e * a = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he, hE⟩ := ih
    let I := Ideal.span (↑(insert a s) : Set R)
    have haI : a ∈ I := Ideal.subset_span (by simp)
    have heI : e ∈ I := Ideal.span_mono (by simp) he
    let t := a + e - a * e
    have htI : t ∈ I := I.sub_mem (I.add_mem haI heI) (I.mul_mem_left a heI)
    refine ⟨t, htI, ?_⟩
    intro x hx
    refine Submodule.span_induction (p := fun y _ => t * y = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hy' : y = a ∨ y ∈ s := by simpa only [Finset.mem_coe, Finset.mem_insert] using hy
      rcases hy' with hy' | hy'
      · rw [hy']
        calc
          t * a = a * a + e * (a - a * a) := by dsimp [t]; ring
          _ = a := by rw [ring_idempotent, sub_self, mul_zero, add_zero]
      · have hey : e * y = y := hE y (Ideal.subset_span hy')
        calc
          t * y = a * y + (1 - a) * (e * y) := by dsimp [t]; ring
          _ = y := by rw [hey]; ring
    · exact mul_zero _
    · intro y z _ _ hy hz
      rw [mul_add, hy, hz]
    · intro r y _ hy
      simpa [smul_eq_mul, mul_left_comm] using congrArg (r * ·) hy

theorem coherent_R (I : Ideal R) (hI : I.FG) : Module.FinitePresentation R I := by
  classical
  obtain ⟨s, hs⟩ := hI
  change Ideal.span (s : Set R) = I at hs
  obtain ⟨e, he, hE⟩ := finite_span_identity s
  rw [hs] at he hE
  let p : R →ₗ[R] I :=
    { toFun := fun x => ⟨x * e, I.mul_mem_left x he⟩
      map_add' := by intro x y; apply Subtype.ext; exact add_mul x y e
      map_smul' := by intro c x; apply Subtype.ext; exact mul_assoc c x e }
  have hpi : p.comp I.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (mul_comm _ _).trans (hE x x.property)
  let : Module.Projective R I := Module.Projective.of_split I.subtype p hpi
  let : Module.Finite R I :=
    Module.Finite.of_surjective p (fun x => ⟨x, LinearMap.congr_fun hpi x⟩)
  exact Module.finitePresentation_of_projective R I

end MOLim372953

end

/- TowerSolvability.lean -/
section

open scoped BigOperators

namespace MOLim372953

private def diagonalSequence (values : ℕ → ZMod 2) : R :=
  ⟨(values, values), by
    change {k | values k ≠ values k}.Finite
    simp⟩

/-- The initial value on the masked side is the prefix sum at the index
where that coordinate will be deleted. Its diagonal lift gives an initial
value in the pair ring. Subtracting finite prefixes keeps every term there. -/
private theorem mask_difference_surjective
    (coordinate : (ℕ → ZMod 2) × (ℕ → ZMod 2) → (ℕ → ZMod 2))
    (coordinate_diagonal : ∀ v, coordinate (v, v) = v)
    (coordinate_sub : ∀ a b, coordinate (a - b) = coordinate a - coordinate b)
    (mask : ℕ → R)
    (mask_fixed : ∀ n (x : R), coordinate x.val n = 0 → mask n * x = x) :
    Function.Surjective (fun x : ℕ → R => fun n => x n - mask n * x (n+1)) := by
  intro b
  let prefixSum (n : ℕ) : R := ∑ j ∈ Finset.range n, b j
  let c : R := diagonalSequence (fun k => coordinate (prefixSum (k+1)).val k)
  let x (n : ℕ) : R := c - prefixSum n
  refine ⟨x, ?_⟩
  funext n
  have hzero : coordinate (x (n+1)).val n = 0 := by
    change coordinate (c.val - (prefixSum (n+1)).val) n = 0
    rw [coordinate_sub]
    change coordinate (c.val) n - coordinate (prefixSum (n+1)).val n = 0
    dsimp only [c, diagonalSequence]
    rw [coordinate_diagonal, sub_self]
  change x n - mask n * x (n+1) = b n
  rw [mask_fixed n _ hzero]
  change (c - prefixSum n) - (c - prefixSum (n+1)) = b n
  have hprefix : prefixSum (n+1) = prefixSum n + b n := Finset.sum_range_succ _ _
  rw [hprefix]
  abel

theorem left_mask_surjective :
    Function.Surjective (fun x : ℕ → R => fun n => x n - leftMask n * x (n+1)) := by
  apply mask_difference_surjective Prod.fst (fun _ => rfl) (fun _ _ => rfl)
  intro n x h
  apply Subtype.ext
  apply Prod.ext
  · funext k
    change (if k = n then 0 else 1) * x.val.1 k = x.val.1 k
    by_cases hk : k = n
    · simpa [hk] using h.symm
    · simp [hk]
  · funext k
    exact one_mul _

theorem right_mask_surjective :
    Function.Surjective (fun x : ℕ → R => fun n => x n - rightMask n * x (n+1)) := by
  apply mask_difference_surjective Prod.snd (fun _ => rfl) (fun _ _ => rfl)
  intro n x h
  apply Subtype.ext
  apply Prod.ext
  · funext k
    exact one_mul _
  · funext k
    change (if k = n then 0 else 1) * x.val.2 k = x.val.2 k
    by_cases hk : k = n
    · simpa [hk] using h.symm
    · simp [hk]

end MOLim372953

end

/- Obstruction.lean -/
section

namespace MOLim372953

/-- The single-coordinate impulse on the left is eventually equal to zero
on the right, so it belongs to the ring. -/
private def spike (i : ℕ) : R :=
  ⟨((fun k => if k = i then 1 else 0),0), by
    change Set.Finite {k : ℕ | (if k = i then (1 : ZMod 2) else 0) ≠ 0}
    apply (Set.finite_singleton i).subset
    intro k hk
    by_contra hn
    change k ≠ i at hn
    exact hk (if_neg hn)⟩

/-- Acting with both masks forces an initial pair of sequences which
differ at every coordinate. -/
theorem tensor_mask_not_surjective :
    ¬ Function.Surjective
      (fun (x : ℕ → R) n => x n - (leftMask n * rightMask n) * x (n+1)) := by
  intro h
  obtain ⟨x,hx⟩ := h spike
  have hleft (n k : ℕ) :
      (x n).val.1 k - (if k = n then 0 else 1) * (x (n+1)).val.1 k =
        if k = n then 1 else 0 := by
    have he := congrArg (fun y : R => y.val.1 k) (congrFun hx n)
    change (x n).val.1 k -
      ((leftMask n).val.1 k * (rightMask n).val.1 k) * (x (n+1)).val.1 k =
        (if k = n then 1 else 0) at he
    simpa only [leftMask_fst,rightMask_fst,mul_one] using he
  have hright (n k : ℕ) :
      (x n).val.2 k - (if k = n then 0 else 1) * (x (n+1)).val.2 k = 0 := by
    have he := congrArg (fun y : R => y.val.2 k) (congrFun hx n)
    change (x n).val.2 k -
      ((leftMask n).val.2 k * (rightMask n).val.2 k) * (x (n+1)).val.2 k = 0 at he
    simpa only [leftMask_snd,rightMask_snd,one_mul] using he
  have hxL (k : ℕ) : (x 0).val.1 k = 1 := by
    refine Nat.decreasingInduction (motive := fun i _ => (x i).val.1 k = 1)
      (fun n hn ih => ?_) ?_ (Nat.zero_le k)
    · have hn' : k ≠ n := by omega
      have hh : (x n).val.1 k = (x (n+1)).val.1 k := by simpa [hn',sub_eq_zero] using hleft n k
      exact hh.trans ih
    · simpa using hleft k k
  have hxR (k : ℕ) : (x 0).val.2 k = 0 := by
    refine Nat.decreasingInduction (motive := fun i _ => (x i).val.2 k = 0)
      (fun n hn ih => ?_) ?_ (Nat.zero_le k)
    · have hn' : k ≠ n := by omega
      have hh : (x n).val.2 k = (x (n+1)).val.2 k := by simpa [hn',sub_eq_zero] using hright n k
      exact hh.trans ih
    · simpa using hright k k
  have hfin := finite_diff (x 0)
  have hall : {k : ℕ | (x 0).val.1 k ≠ (x 0).val.2 k} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    change (x 0).val.1 k ≠ (x 0).val.2 k
    rw [hxL,hxR]
    exact one_ne_zero
  exact Set.infinite_univ.not_finite (hall ▸ hfin)

end MOLim372953

end

/- TensorBridge.lean -/
section

namespace MOLim372953

open TensorProduct

variable {A : Type} [CommRing A]

/-- Multiplication by a fixed scalar, as a linear endomorphism of the free rank-one module. -/
def scalarMap (a : A) : A →ₗ[A] A :=
  LinearMap.lsmul A A a

@[simp] theorem scalarMap_apply (a x : A) : scalarMap a x = a * x := rfl

/-- The canonical identification of the tensor square of the ground ring with
the ground ring carries the tensor of two scalar maps to their product. -/
theorem tensorToRing_map (a b : A) (x : A ⊗[A] A) :
    TensorProduct.lid A A (TensorProduct.map (scalarMap a) (scalarMap b) x) =
      (a * b) * TensorProduct.lid A A x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro p q
    simp [mul_left_comm, mul_comm]
  · intro p q hp hq
    simp only [map_add, hp, hq, mul_add]

/-- Conjugating the tensor tower by the levelwise rank-one tensor equivalence
preserves surjectivity of the product difference map. -/
theorem lim1zero_tensor_scalar_iff (a b : ℕ → A) :
    OMA.S_mo_372953.Lim1Zero (fun _ => A ⊗[A] A)
      (fun n => TensorProduct.map (scalarMap (a n)) (scalarMap (b n))) ↔
    Function.Surjective (fun (x : ℕ → A) n => x n - (a n * b n) * x (n+1)) := by
  change Function.Surjective (fun (x : ℕ → A ⊗[A] A) n =>
    x n - TensorProduct.map (scalarMap (a n)) (scalarMap (b n)) (x (n+1))) ↔ _
  let e := TensorProduct.lid A A
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (fun n => e.symm (y n))
    refine ⟨fun n => e (x n), funext fun n => ?_⟩
    have he := congrArg (⇑e) (congrFun hx n)
    simpa only [map_sub, e, tensorToRing_map, LinearEquiv.apply_symm_apply] using he
  · intro h y
    obtain ⟨x,hx⟩ := h (fun n => e (y n))
    refine ⟨fun n => e.symm (x n), funext fun n => e.injective ?_⟩
    simpa only [map_sub, e, tensorToRing_map, LinearEquiv.apply_symm_apply] using congrFun hx n


/-- It is enough to exhibit two scalar towers over one coherent ring for
which the componentwise product tower has a nonsurjective difference map. -/
theorem disproof_of_scalar_towers
    (A : Type) [CommRing A] (coherent : OMA.S_mo_372953.IsCoherent A)
    (a b : ℕ → A)
    (ha : Function.Surjective (fun (x : ℕ → A) n => x n - a n * x (n+1)))
    (hb : Function.Surjective (fun (x : ℕ → A) n => x n - b n * x (n+1)))
    (hab : ¬ Function.Surjective (fun (x : ℕ → A) n => x n - (a n * b n) * x (n+1))) :
    ¬ (type_of% @OMA.S_mo_372953.main) := by
  intro h
  have ht := h A coherent (fun _ => A) (fun _ => A)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun n => scalarMap (a n)) (fun n => scalarMap (b n)) ha hb
  exact hab ((lim1zero_tensor_scalar_iff a b).mp ht)

end MOLim372953

end

/- AssembledDisproof.lean -/
section

theorem MOLim372953.tensor_disproof : ¬ (type_of% @OMA.S_mo_372953.main) :=
  MOLim372953.disproof_of_scalar_towers MOLim372953.R MOLim372953.coherent_R
    MOLim372953.leftMask MOLim372953.rightMask
    MOLim372953.left_mask_surjective MOLim372953.right_mask_surjective
    MOLim372953.tensor_mask_not_surjective

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372953.main) :=
  _root_.MOLim372953.tensor_disproof
