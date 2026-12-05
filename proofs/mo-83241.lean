import OMAStatements.S_mo_83241
open OMA.S_mo_83241
namespace OMAAux_S_mo_83241
open DualNumber
theorem main_aux :
    (∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      Nonempty (PointsEquiv k p)) ∧
    ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E  := by
  constructor
  · intro k _ p _ _
    have hp : p.Prime := Fact.out
    have key : ∀ (R : Type) [CommRing R] [Algebra k R] (x : R),
        (x + 1) ^ p = x ^ p + 1 ∧ (x - 1) ^ p = x ^ p - 1 := by
      intro R _ _ x
      rcases subsingleton_or_nontrivial R with h | h
      · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
        exact ⟨by rw [add_pow_char, one_pow], by rw [sub_pow_char, one_pow]⟩
    refine ⟨{ equiv := fun R _ _ =>
      { toFun := fun x => ⟨x.val + 1, by rw [(key R x.val).1, x.property, zero_add]⟩
        invFun := fun y => ⟨y.val - 1, by rw [(key R y.val).2, y.property, sub_self]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }, natural := ?_ }⟩
    intro R S _ _ _ _ f x
    simp
  · rintro ⟨E, hE⟩
    have hε : (ε : (DualNumber (ZMod 2))) ^ 2 = 0 := by rw [pow_two, eps_mul_eps]
    set u : (DualNumber (ZMod 2)) := (E.equiv (DualNumber (ZMod 2)) ⟨ε, hε⟩).val with hu
    have hu2 : u ^ 2 = 1 := (E.equiv (DualNumber (ZMod 2)) ⟨ε, hε⟩).property
    have hfst : TrivSqZeroExt.fst u = 1 := by
      have := congrArg TrivSqZeroExt.fst hu2
      rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_one] at this
      have h2 : ∀ a : ZMod 2, a ^ 2 = 1 → a = 1 := by decide
      exact h2 _ this
    set b : ZMod 2 := TrivSqZeroExt.snd u with hb
    have hform : u = 1 + algebraMap (ZMod 2) (DualNumber (ZMod 2)) b * ε := by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hfst, TrivSqZeroExt.algebraMap_eq_inl]
      · simp [TrivSqZeroExt.algebraMap_eq_inl, ← hb]
    have gen : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x : Alpha 2 R),
        (E.equiv R x).val = 1 + algebraMap (ZMod 2) R b * x.val := by
      intro R _ _ x
      have hx : x.val * x.val = 0 := by rw [← pow_two]; exact x.property
      let g : (DualNumber (ZMod 2)) →ₐ[ZMod 2] R := DualNumber.lift
        ⟨(Algebra.ofId (ZMod 2) R, x.val), hx, fun a => Commute.all _ _⟩
      have hg : g ε = x.val := by simp [g]
      have h := E.natural (DualNumber (ZMod 2)) R g ⟨ε, hε⟩
      rw [← hu] at h
      have e : (⟨g ε, by rw [← map_pow, hε, map_zero]⟩ : Alpha 2 R) = x := Subtype.ext hg
      rw [e] at h
      rw [← h, hform, map_add, map_one, map_mul, AlgHom.commutes, hg]
    have hb1 : b = 1 := by
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 b with h0 | h1
      · exfalso
        have h0' : (0 : (DualNumber (ZMod 2))) ^ 2 = 0 := by simp
        have : E.equiv (DualNumber (ZMod 2)) ⟨ε, hε⟩ = E.equiv (DualNumber (ZMod 2)) ⟨0, h0'⟩ := by
          apply Subtype.ext
          rw [gen, gen, h0]
          simp
        have := congrArg Subtype.val ((E.equiv (DualNumber (ZMod 2))).injective this)
        have := congrArg TrivSqZeroExt.snd this
        simp at this
      · exact h1
    let x : (DualNumber (DualNumber (ZMod 2))) := algebraMap (DualNumber (ZMod 2)) (DualNumber (DualNumber (ZMod 2))) ε
    let y : (DualNumber (DualNumber (ZMod 2))) := ε
    have hx : x ^ 2 = 0 := by rw [← map_pow, hε, map_zero]
    have hy : y ^ 2 = 0 := by rw [pow_two]; exact eps_mul_eps
    have hxy : (x + y) ^ 2 = 0 := by
      have h2 : (2 : (DualNumber (DualNumber (ZMod 2)))) = 0 := by
        have : (2 : ZMod 2) = 0 := by decide
        have := congrArg (algebraMap (ZMod 2) (DualNumber (DualNumber (ZMod 2)))) this
        simpa only [map_ofNat, map_zero] using this
      rw [pow_two] at hx hy ⊢
      linear_combination hx + hy + (x * y) * h2
    have H := hE (DualNumber (DualNumber (ZMod 2))) ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hxy⟩ rfl
    rw [gen, gen, gen, hb1, map_one] at H
    simp only [one_mul] at H
    have hz : x * y = 0 := by linear_combination -H
    have := congrArg (fun w : (DualNumber (DualNumber (ZMod 2))) => TrivSqZeroExt.snd (TrivSqZeroExt.snd w)) hz
    simp [x, y, TrivSqZeroExt.algebraMap_eq_inl] at this
end OMAAux_S_mo_83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by exact @OMAAux_S_mo_83241.main_aux
