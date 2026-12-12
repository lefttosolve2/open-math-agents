import OMAStatements.S_mo_92030
import Mathlib

/-!
The derivations force every structure constant of the bracket of two basis vectors to vanish
unless the weight of the third vector is the sum of the two weights; since the weights are
distinct, the root bracket term is the full expansion of the bracket in the basis. The
relations are then exactly the statement that the degree-one generators define a Lie algebra
morphism, and the claim is the universal property of the enveloping algebra together with the
fact that the divided power of degree one is the element itself.
-/

open OMA.S_mo_92030 in
theorem OMA.solution : type_of% @OMA.S_mo_92030.main := by
  intro K L I H _ _ _ _ _ b d weight hd
  let _ : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  have S : ∀ i j k, b.repr ⁅b i, b j⁆ k ≠ 0 → weight k = weight i + weight j := by
    intro i j k hne
    funext h
    have h1 : d h ⁅b i, b j⁆ = (weight j h + weight i h) • ⁅b i, b j⁆ := by
      rw [LieDerivation.apply_lie_eq_add, hd, hd, lie_smul, smul_lie, add_smul]
    have h2 : ∀ z : L, b.repr (d h z) k = b.repr z k * weight k h := by
      intro z
      have hz : d h z = ∑ l, (b.repr z l * weight l h) • b l := by
        conv_lhs => rw [← b.sum_repr z]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hd, smul_smul]
      rw [hz, b.repr_sum_self]
    have h3 := h2 ⁅b i, b j⁆
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
    show weight k h = weight i h + weight j h
    exact mul_left_cancel₀ hne (by linear_combination (-1 : K) * h3)
  have hdpU : ∀ a : UniversalEnvelopingAlgebra K L, dividedPower (K := K) a 1 = a := by
    intro a
    simp [dividedPower]
  have hE : ∀ i j, UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
      UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) =
      ∑ k, b.repr ⁅b i, b j⁆ k • UniversalEnvelopingAlgebra.ι K (b k) := by
    intro i j
    have h0 : UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ =
        UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
        UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    have h1 : UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ =
        ∑ k, b.repr ⁅b i, b j⁆ k • UniversalEnvelopingAlgebra.ι K (b k) := by
      conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    exact h0.symm.trans h1
  have hCU : ∀ (x : I → ℕ → UniversalEnvelopingAlgebra K L) (i j : I),
      rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
    intro x i j
    unfold rootBracket
    split_ifs with h
    · rw [Finset.sum_eq_single h.choose]
      · intro k _ hk
        have h0 : b.repr ⁅b i, b j⁆ k = 0 := by
          by_contra hne
          exact hk (weight.injective ((S i j k hne).trans h.choose_spec.symm))
        rw [h0, zero_smul]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · symm
      apply Finset.sum_eq_zero
      intro k _
      have h0 : b.repr ⁅b i, b j⁆ k = 0 := by
        by_contra hne
        exact h ⟨k, S i j k hne⟩
      rw [h0, zero_smul]
  refine ⟨⟨fun i n => ?_, fun i j => ?_⟩, ?_⟩
  · show dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n =
      dividedPower (K := K) (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) 1) n
    rw [hdpU]
  · rw [hCU]
    simp only [hdpU]
    exact hE i j
  · intro A _ _ x
    let _ : LieRing A := LieRing.ofAssociativeRing
    have hdpA : ∀ a : A, dividedPower (K := K) a 1 = a := by
      intro a
      simp [dividedPower]
    have hCA : ∀ (i j : I),
        rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
      intro i j
      unfold rootBracket
      split_ifs with h
      · rw [Finset.sum_eq_single h.choose]
        · intro k _ hk
          have h0 : b.repr ⁅b i, b j⁆ k = 0 := by
            by_contra hne
            exact hk (weight.injective ((S i j k hne).trans h.choose_spec.symm))
          rw [h0, zero_smul]
        · intro hn
          exact absurd (Finset.mem_univ _) hn
      · symm
        apply Finset.sum_eq_zero
        intro k _
        have h0 : b.repr ⁅b i, b j⁆ k = 0 := by
          by_contra hne
          exact h ⟨k, S i j k hne⟩
        rw [h0, zero_smul]
    have hFb : ∀ F : UniversalEnvelopingAlgebra K L →ₐ[K] A,
        (∀ i n, F (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n) →
        ∀ i, F (UniversalEnvelopingAlgebra.ι K (b i)) = x i 1 := by
      intro F hF i
      have h0 := hF i 1
      rw [hdpU] at h0
      exact h0
    constructor
    · rintro ⟨hx1, hx2⟩
      have hx2' : ∀ i j, x i 1 * x j 1 - x j 1 * x i 1 = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 :=
        fun i j => (hx2 i j).trans (hCA i j)
      have hφ : ∀ i, b.constr K (fun i => x i 1) (b i) = x i 1 := b.constr_basis K _
      have hA : ∀ i j, b.constr K (fun i => x i 1) ⁅b i, b j⁆ =
          b.constr K (fun i => x i 1) (b i) * b.constr K (fun i => x i 1) (b j) -
          b.constr K (fun i => x i 1) (b j) * b.constr K (fun i => x i 1) (b i) := by
        intro i j
        rw [hφ i, hφ j, hx2' i j]
        conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hφ]
      have hB : ∀ i z, b.constr K (fun i => x i 1) ⁅b i, z⁆ =
          b.constr K (fun i => x i 1) (b i) * b.constr K (fun i => x i 1) z -
          b.constr K (fun i => x i 1) z * b.constr K (fun i => x i 1) (b i) := by
        intro i z
        have e : b.constr K (fun i => x i 1) ∘ₗ (LieAlgebra.ad K L (b i)) =
            LinearMap.mulLeft K (b.constr K (fun i => x i 1) (b i)) ∘ₗ
                b.constr K (fun i => x i 1) -
              LinearMap.mulRight K (b.constr K (fun i => x i 1) (b i)) ∘ₗ
                b.constr K (fun i => x i 1) :=
          b.ext (fun j => hA i j)
        exact LinearMap.congr_fun e z
      have hC : ∀ y z, b.constr K (fun i => x i 1) ⁅y, z⁆ =
          b.constr K (fun i => x i 1) y * b.constr K (fun i => x i 1) z -
          b.constr K (fun i => x i 1) z * b.constr K (fun i => x i 1) y := by
        intro y z
        have e : b.constr K (fun i => x i 1) ∘ₗ (LieAlgebra.ad K L z) =
            LinearMap.mulLeft K (b.constr K (fun i => x i 1) z) ∘ₗ
                b.constr K (fun i => x i 1) -
              LinearMap.mulRight K (b.constr K (fun i => x i 1) z) ∘ₗ
                b.constr K (fun i => x i 1) :=
          b.ext (fun i => by
            show b.constr K (fun i => x i 1) ⁅z, b i⁆ =
              b.constr K (fun i => x i 1) z * b.constr K (fun i => x i 1) (b i) -
              b.constr K (fun i => x i 1) (b i) * b.constr K (fun i => x i 1) z
            rw [← lie_skew, map_neg, hB i z, neg_sub])
        have h0 : b.constr K (fun i => x i 1) ⁅z, y⁆ =
            b.constr K (fun i => x i 1) z * b.constr K (fun i => x i 1) y -
            b.constr K (fun i => x i 1) y * b.constr K (fun i => x i 1) z :=
          LinearMap.congr_fun e y
        rw [← lie_skew, map_neg, h0, neg_sub]
      let g : L →ₗ⁅K⁆ A :=
        { b.constr K (fun i => x i 1) with
          map_lie' := fun {y z} =>
            (hC y z).trans (LieRing.of_associative_ring_bracket _ _).symm }
      have hgb : ∀ i, UniversalEnvelopingAlgebra.lift K g (UniversalEnvelopingAlgebra.ι K (b i)) =
          x i 1 := by
        intro i
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        exact hφ i
      refine ⟨UniversalEnvelopingAlgebra.lift K g, ?_, ?_⟩
      · intro i n
        show UniversalEnvelopingAlgebra.lift K g
          (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n
        rw [hx1 i n]
        simp only [dividedPower]
        rw [map_smul, map_pow, hgb i]
      · intro F' hF'
        apply UniversalEnvelopingAlgebra.hom_ext
        refine LieHom.ext (fun y => ?_)
        have e : F'.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι K).toLinearMap =
            (UniversalEnvelopingAlgebra.lift K g).toLinearMap ∘ₗ
              (UniversalEnvelopingAlgebra.ι K).toLinearMap :=
          b.ext (fun i => by
            show F' (UniversalEnvelopingAlgebra.ι K (b i)) =
              UniversalEnvelopingAlgebra.lift K g (UniversalEnvelopingAlgebra.ι K (b i))
            rw [hgb i, hFb F' hF' i])
        exact LinearMap.congr_fun e y
    · rintro ⟨F, hF, -⟩
      have hF1 := hFb F hF
      refine ⟨fun i n => ?_, fun i j => ?_⟩
      · rw [← hF i n]
        simp only [dividedPower]
        rw [map_smul, map_pow, hF1 i]
      · rw [hCA i j]
        have h0 := congrArg F (hE i j)
        simp only [map_sub, map_mul, map_sum, map_smul, hF1] at h0
        exact h0
