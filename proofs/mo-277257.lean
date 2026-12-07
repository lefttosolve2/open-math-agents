import OMAStatements.S_mo_277257

open scoped BigOperators

private lemma repr_mul_sum
    {k A σ : Type*} [Field k] [Ring A] [Algebra k A] [Fintype σ]
    (e : Module.Basis σ k A) (g : A) (c : σ → k) (j : σ) :
    (e.repr (g * (∑ s, c s • e s))) j =
      ∑ s, c s * (e.repr (g * e s)) j := by
  have hsmul : ∀ (r : k) (a : A), g * (r • a) = r • (g * a) := by
    intro r a
    calc
      g * (r • a) = g * (algebraMap k A r * a) := by rw [Algebra.smul_def]
      _ = (g * algebraMap k A r) * a := by rw [← mul_assoc]
      _ = (algebraMap k A r * g) * a := by rw [← Algebra.commutes r g]
      _ = algebraMap k A r * (g * a) := by rw [mul_assoc]
      _ = r • (g * a) := by rw [Algebra.smul_def]
  calc
    (e.repr (g * (∑ s, c s • e s))) j
        = (e.repr (∑ s, g * (c s • e s))) j := by
            rw [Finset.mul_sum]
    _ = (e.repr (∑ s, c s • (g * e s))) j := by
            have h : (∑ s, g * (c s • e s)) = ∑ s, c s • (g * e s) := by
              apply Finset.sum_congr rfl
              intro s hs
              exact hsmul (c s) (e s)
            rw [h]
    _ = (∑ s, e.repr (c s • (g * e s))) j := by
            rw [map_sum]
    _ = ∑ s, c s * (e.repr (g * e s)) j := by
            simp [Finset.sum_apply, smul_eq_mul, map_smul]

theorem OMA.solution : type_of% @OMA.S_mo_277257.main := by
  intro k A ι σ hk hA hAlg hσ x e hgen g
  constructor
  · intro hleft i
    rcases hleft (x i) 1 with ⟨w, hw⟩
    have hw' : x i * g = g * w := by simpa using hw
    let c : σ → k := fun s => e.repr w s
    have hsum : (∑ s, c s • e s) = w := by
      simpa [c] using e.sum_repr w
    refine ⟨c, ?_⟩
    intro j
    calc
      (e.repr (x i * g)) j = (e.repr (g * w)) j := by rw [hw']
      _ = (e.repr (g * (∑ s, c s • e s))) j := by rw [hsum]
      _ = ∑ s, c s * (e.repr (g * e s)) j := repr_mul_sum e g c j
  · intro hright
    let S : Subalgebra k A :=
    { carrier := {a : A | ∃ w : A, a * g = g * w}
      mul_mem' := by
        intro a b ha hb
        rcases ha with ⟨wa, ha⟩
        rcases hb with ⟨wb, hb⟩
        exact ⟨wa * wb, by
          calc
            (a * b) * g = a * (b * g) := by rw [mul_assoc]
            _ = a * (g * wb) := by rw [hb]
            _ = (a * g) * wb := by rw [← mul_assoc]
            _ = (g * wa) * wb := by rw [ha]
            _ = g * (wa * wb) := by rw [mul_assoc]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        intro a b ha hb
        rcases ha with ⟨wa, ha⟩
        rcases hb with ⟨wb, hb⟩
        exact ⟨wa + wb, by
          calc
            (a + b) * g = a * g + b * g := by rw [add_mul]
            _ = g * wa + g * wb := by rw [ha, hb]
            _ = g * (wa + wb) := by rw [mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := by
        intro r
        exact ⟨algebraMap k A r, Algebra.commutes r g⟩ }
    have hx : ∀ i, x i ∈ S := by
      intro i
      rcases hright i with ⟨c, hc⟩
      refine ⟨∑ s, c s • e s, ?_⟩
      apply e.repr.injective
      ext j
      rw [repr_mul_sum e g c j]
      exact hc j
    have hle : Algebra.adjoin k (Set.range x) ≤ S := by
      rw [Algebra.adjoin_le_iff]
      rintro a ⟨i, rfl⟩
      exact hx i
    have htop : (⊤ : Subalgebra k A) ≤ S := by
      rw [← hgen]
      exact hle
    have hS : S = ⊤ := le_antisymm le_top htop
    intro a z
    have ha : a ∈ S := by
      rw [hS]
      simp
    rcases ha with ⟨u, hu⟩
    refine ⟨u * z, ?_⟩
    calc
      a * (g * z) = (a * g) * z := by rw [← mul_assoc]
      _ = (g * u) * z := by rw [hu]
      _ = g * (u * z) := by rw [mul_assoc]
