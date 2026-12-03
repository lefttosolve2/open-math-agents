import OMAStatements.S_arxiv_2503_18827

open Polynomial

private def asMap (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    [Algebra (ZMod p) K] : K →ₗ[ZMod p] K where
  toFun x := x ^ p - x
  map_add' x y := by
    change frobenius K p (x + y) - (x + y) = _
    rw [map_add]
    change x ^ p + y ^ p - (x + y) = _
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card]
    ring

private theorem primeRoot (p : ℕ) [hp : Fact p.Prime] (L : Type) [Field L]
    [Algebra (ZMod p) L] (z : L) (hz : z ^ p - z = 0) :
    ∃ c : ZMod p, algebraMap (ZMod p) L c = z := by
  let f : (ZMod p)[X] := X ^ p - X
  let i := algebraMap (ZMod p) L
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hs : f.Splits := by
    apply (splits_iff_card_roots).2
    change (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree
    have hroots : (X ^ p - X : (ZMod p)[X]).roots =
        (Finset.univ : Finset (ZMod p)).val := by
      simpa only [hcard] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [hroots, ← Finset.card_def, Finset.card_univ, hcard,
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.out.one_lt]
  have hm : f.map i = X ^ p - X := by simp [f]
  have hne : f.map i ≠ 0 := by
    rw [hm]
    exact FiniteField.X_pow_card_sub_X_ne_zero L hp.out.one_lt
  have hroot : z ∈ (f.map i).roots := by
    rw [mem_roots hne, hm, IsRoot.def]
    simpa using hz
  rw [hs.roots_map i, Multiset.mem_map] at hroot
  obtain ⟨c, _, hc⟩ := hroot
  exact ⟨c, hc⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p hp K L ι _ _ _ _ _ _ _ _ _ a α ha
  have hsum (c : ι → ZMod p) :
      asMap p L (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [show asMap p L (α i) = _ from ha i]
  constructor
  · intro h c ⟨b, hb⟩
    apply h c
    have he : asMap p L ((∑ i, c i • α i) - algebraMap K L b) = 0 := by
      rw [map_sub, hsum, ← hb]
      change _ - ((algebraMap K L b) ^ p - algebraMap K L b) = 0
      rw [← map_pow, ← map_sub, sub_self]
    obtain ⟨d, hd⟩ := primeRoot p L _ he
    refine ⟨algebraMap (ZMod p) K d + b, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply, hd, sub_add_cancel]
  · intro h c ⟨b, hb⟩
    apply h c
    refine ⟨b, (algebraMap K L).injective ?_⟩
    rw [← hsum, ← hb]
    simp [asMap]
