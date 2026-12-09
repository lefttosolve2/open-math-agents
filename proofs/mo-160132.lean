import OMAStatements.S_mo_160132

open Polynomial

namespace OMA.Aux160132

lemma gen {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (hs : Function.Surjective f)
    (hk : ∀ n : Ideal A, n.IsMaximal → ∀ x, f x = 0 → x ∈ n ^ 2) :
    Set.BijOn (Ideal.comap f) {m : Ideal B | m.IsMaximal} {n : Ideal A | n.IsMaximal} ∧
    (∀ m : Ideal B, m.IsMaximal →
      Function.Bijective (Ideal.mapCotangent (Ideal.comap f m) m f le_rfl)) := by
  have hker : ∀ n : Ideal A, n.IsMaximal → Ideal.comap f ⊥ ≤ n ^ 2 := by
    intro n hn x hx
    exact hk n hn x (by simpa using hx)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro m hm
    have : m.IsMaximal := hm
    exact Ideal.comap_isMaximal_of_surjective f hs
  · intro m _ m' _ h
    exact Ideal.comap_injective_of_surjective f hs h
  · intro n hn
    have : n.IsMaximal := hn
    have hle : RingHom.ker f ≤ n := by
      intro x hx
      exact Ideal.pow_le_self two_ne_zero (hk n hn x (by simpa using hx))
    have : (Ideal.map f n).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hs hle
    refine ⟨Ideal.map f n, this, ?_⟩
    rw [Ideal.comap_map_of_surjective _ hs]
    exact sup_eq_left.mpr (le_trans (hker n hn) (Ideal.pow_le_self two_ne_zero))
  · intro m hm
    have : m.IsMaximal := hm
    have hn : (Ideal.comap f m).IsMaximal := Ideal.comap_isMaximal_of_surjective f hs
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      obtain ⟨⟨x, hx⟩, rfl⟩ := (Ideal.comap f m).toCotangent_surjective z
      rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hz
      have hmap : Ideal.map f (Ideal.comap f m) = m := Ideal.map_comap_of_surjective f hs m
      have h1 : f x ∈ Ideal.map f ((Ideal.comap f m) ^ 2) := by
        rw [Ideal.map_pow, hmap]
        exact hz
      have h2 : x ∈ Ideal.comap f (Ideal.map f ((Ideal.comap f m) ^ 2)) := h1
      rw [Ideal.comap_map_of_surjective _ hs] at h2
      have h3 : x ∈ (Ideal.comap f m) ^ 2 := by
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h2
        have hb' : b ∈ (Ideal.comap f m) ^ 2 := hker _ hn hb
        rw [← hab]
        exact add_mem ha hb'
      rw [Ideal.toCotangent_eq_zero]
      exact h3
    · intro z
      obtain ⟨⟨y, hy⟩, rfl⟩ := m.toCotangent_surjective z
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨(Ideal.comap f m).toCotangent ⟨x, hy⟩, by simp⟩

end OMA.Aux160132

theorem OMA.solution : type_of% @OMA.S_mo_160132.main := by
  have hle : Ideal.span {(X : ℂ[X]) ^ 3} ≤ Ideal.span {(X : ℂ[X]) ^ 2} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow X (by norm_num)
  let f : (ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 3}) →ₐ[ℂ] (ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 2}) :=
    Ideal.Quotient.factorₐ ℂ hle
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  have hk : ∀ n : Ideal (ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 3}), n.IsMaximal →
      ∀ x, f x = 0 → x ∈ n ^ 2 := by
    intro n hn x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 : Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 2}) y = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨r, rfl⟩ := h0
    have hX : Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) X ∈ n := by
      refine Ideal.IsPrime.mem_of_pow_mem hn.isPrime 3 ?_
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact n.zero_mem
    have : Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) (X ^ 2 * r)
        = (Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) X) ^ 2
          * Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) r := by
      rw [map_mul, map_pow]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX 2)
  obtain ⟨h1, h2⟩ := OMA.Aux160132.gen f hs hk
  refine ⟨ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 3}, ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 2},
    inferInstance, inferInstance, inferInstance, inferInstance, f, ?_, ?_, h1, h2, ?_⟩
  · exact (AdjoinRoot.powerBasis' (g := (X : ℂ[X]) ^ 3) (monic_X_pow 3)).finite
  · exact (AdjoinRoot.powerBasis' (g := (X : ℂ[X]) ^ 2) (monic_X_pow 2)).finite
  · intro hb
    have hz : f (Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) (X ^ 2)) = 0 := by
      show Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 2}) (X ^ 2) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h0 := hb.1 (hz.trans (map_zero f).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h0
    have := h0 2 (by norm_num)
    simp at this
