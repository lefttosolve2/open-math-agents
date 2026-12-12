import OMAStatements.S_mo_316116

open OMA.S_mo_316116
open scoped TensorProduct

namespace OMA.P_mo_316116

private theorem swap_pair (r : Cell) : act r = (r.2, r.1) := rfl

private theorem aug_pair (r : Cell) : aug r = r.1 + r.2 := rfl

private theorem boundary_pair (r : Cell) : boundary r = (aug r, aug r) := by
  change (r.1 + r.2, r.2 + r.1) = (r.1 + r.2, r.1 + r.2)
  rw [add_comm r.2 r.1]

private theorem cell_basis (r : Cell) : r = r.1 • gen + r.2 • act gen := by
  apply Prod.ext <;> simp [gen, swap_pair]

private theorem aug_swap (r : Cell) : aug (act r) = aug r := add_comm _ _

private theorem sum_diag (a : K) : a + a = 0 := ZModModule.add_self a

private theorem aug_zero_iff (r : Cell) : aug r = 0 ↔ r.1 = r.2 := by
  rw [aug_pair, ← ZModModule.sub_eq_add, sub_eq_zero]

private theorem boundary_range (r : Cell) : r ∈ LinearMap.range boundary ↔ r.1 = r.2 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [boundary_pair]
  · intro h
    refine ⟨(r.1, 0), ?_⟩
    rw [boundary_pair]
    exact Prod.ext (by simp [aug_pair]) (by simpa [aug_pair] using h)

private theorem invariant_value {B : Type} [CommRing B] [Algebra K B]
    (f : Cell →ₗ[K] B) (h : ∀ r, f (act r) = f r) (r : Cell) :
    f r = aug r • f gen ∧ f (boundary r) = 0 := by
  have hv (v : Cell) : f v = aug v • f gen := by
    conv_lhs => rw [cell_basis v]
    simp [h, aug_pair, add_smul]
  exact ⟨hv r, by rw [hv (boundary r), aug_pair (boundary r), boundary_pair, sum_diag, zero_smul]⟩

private theorem point_sq {B : Type} [CommRing B] (p : Polynomial B) (q k : ℕ) :
    proposedSq p q k = (if k = q then coefficientSq p q k else 0) := by
  by_cases he : k = q
  · subst k
    simp [proposedSq, coefficientSq, restrictPoint, Polynomial.eval_monomial]
  · by_cases hk : k ≤ q
    · have hp : q - k ≠ 0 := by omega
      simp [proposedSq, restrictPoint, Polynomial.eval_monomial, he, hk, zero_pow hp]
    · simp [proposedSq, he, hk]

private theorem expansion_coeff {A B : Type} [AddCommGroup A] [Module K A]
    [CommRing B] [Algebra K B] (F : Family A B) (h : Equivariant F)
    (x : A) (q i : ℕ) (hi : i < 2*q+1) :
    (expansion F x q).coeff i = F i gen (x ⊗ₜ[K] x) := by
  rw [expansion, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_monomial_same]
    exact h i gen x x
  · intro j _ hj
    exact Polynomial.coeff_monomial_of_ne _ hj.symm
  · exact fun hn => (hn (Finset.mem_range.mpr hi)).elim

private theorem sphere_exists : Nonempty SphereInf := by
  refine ⟨⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · apply (Set.finite_singleton (0 : ℕ)).subset
    intro i hi
    by_contra h
    exact hi (if_neg h)
  · rw [tsum_eq_single 0 (fun i hi => by simp [hi])]
    norm_num

private theorem antipode_ne (b : SphereInf) : antipode b ≠ b := by
  intro h
  have hz (i : ℕ) : b.val i = 0 := by
    have hi : -b.val i = b.val i := congrArg (fun z : SphereInf => z.val i) h
    linarith
  have hs := b.property.2
  simp [hz] at hs

private theorem quotient_swap {X : Type} [TopologicalSpace X] {q : ℕ}
    (w : W) (a c : Co X q) : balancedInput (w ∘ antipode) c a = balancedInput w a c := by
  apply sub_eq_zero.mp
  rw [balancedInput, balancedInput, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨w, c, a, rfl⟩

end OMA.P_mo_316116

open OMA.P_mo_316116

theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  classical
  refine ⟨⟨fun a => ⟨(a, 0), by simp [aug_pair]⟩, cell_basis, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, sphere_exists, ?_, ?_⟩
  · intro r
    simp [swap_pair, boundary_pair, aug_pair, add_comm]
  · ext r
    rw [boundary_range, LinearMap.mem_ker, aug_zero_iff]
  · ext r
    rw [boundary_range, LinearMap.mem_ker, boundary_pair]
    change r.1 = r.2 ↔ (aug r, aug r) = (0, 0)
    exact (aug_zero_iff r).symm.trans ⟨fun h => by rw [h], fun h => congrArg Prod.fst h⟩
  · intro B _ _ f
    exact ⟨fun h => ⟨fun r => (invariant_value f h r).1, fun r => (invariant_value f h r).2⟩,
      fun h r => by rw [h.1 (act r), h.1 r, aug_swap]⟩
  · intro B _ p q k
    refine ⟨?_, (Polynomial.coeff_zero_eq_eval_zero p).symm, ?_, point_sq p q k, ?_⟩
    · intro ρ hc hx
      have he : ρ = Polynomial.evalRingHom (0 : B) :=
        Polynomial.ringHom_ext (by simpa using hc) (by simpa using hx)
      rw [he]
      rfl
    · intro h x hx
      simpa [point_sq, Nat.ne_of_lt h, eq_comm] using hx
    · by_cases he : k = q <;> simp [point_sq, he, eq_comm]
  · intro A B _ _ _ _ F h x q k
    have hd (i : ℕ) : mayD F x i = F i gen (x ⊗ₜ[K] x) := by simp [mayD]
    have hsq (j : ℕ) (hj : j ≤ q) :
        maySq F x q j = F (q-j) gen (x ⊗ₜ[K] x) := by
      unfold maySq
      rw [show (q : ℤ) - (j : ℤ) = ((q-j : ℕ) : ℤ) by omega, hd]
    have hc : coefficientSq (expansion F x q) q k = maySq F x q k := by
      by_cases hk : k ≤ q
      · rw [coefficientSq, if_pos hk, expansion_coeff F h x q (q-k) (by omega), hsq k hk]
      · have hn : (q : ℤ) - (k : ℤ) < 0 := by omega
        simp [coefficientSq, maySq, mayD, hk, hn]
    refine ⟨fun i r => ?_, hc, ?_, fun hlt hn => ?_⟩
    · rw [hd]
      exact invariant_value (contract F x i) (fun r => h i r x x) r
    · rw [restrictPoint, ← Polynomial.coeff_zero_eq_eval_zero, expansion_coeff F h x q 0 (by omega),
        hsq q le_rfl, Nat.sub_self]
    · simpa [point_sq, Nat.ne_of_lt hlt, eq_comm] using hn
  · intro b
    apply Subtype.ext
    funext i
    exact neg_neg _
  · intro X _ hn q b
    have ht (w : W) (a c : Co X q) (s : C(Δ (q+q), X)) :
        theta b w a c s = w b * a (s.comp (face (fun i => ⟨i.val, by omega⟩))) *
          c (s.comp (face (fun i => ⟨q+i.val, by omega⟩))) := rfl
    have hfail : ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c := by
      intro h
      let w : W := fun z => if z = b then 1 else 0
      have he := congrFun (h w (fun _ => 1) (fun _ => 1)) (ContinuousMap.const _ hn.some)
      simp [ht, w, Function.comp_apply, antipode_ne b] at he
    refine ⟨ht, ?_, hfail, ?_⟩
    · intro F
      constructor
      · intro h
        have hk : relations X q ≤ LinearMap.ker F := by
          apply Submodule.span_le.mpr
          rintro z ⟨w, a, c, rfl⟩
          change pureInput (w ∘ antipode) a c - pureInput w c a ∈ LinearMap.ker F
          rw [LinearMap.mem_ker, map_sub, h w c a, sub_self]
        exact ⟨(relations X q).liftQ F hk, fun z => rfl⟩
      · rintro ⟨T, hT⟩ w a c
        rw [← hT, ← hT]
        exact congrArg T (quotient_swap w a c)
    · rintro ⟨T, hT⟩
      apply hfail
      intro w a c
      rw [← hT, ← hT, quotient_swap]
