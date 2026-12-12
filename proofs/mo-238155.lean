import OMAStatements.S_mo_238155

open OMA.S_mo_238155

namespace OMA.P_mo_238155

theorem idem_zero {R S : Type*} [Ring R] [Ring S] (q : R →+* S) (hn : NilKernel q)
    (e : R) (he : e * e = e) : q e = 0 ↔ e = 0 := by
  constructor
  · intro h
    exact IsIdempotentElem.eq_zero_of_isNilpotent he (hn e h)
  · intro h
    rw [h, map_zero]

theorem lift_family {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
    (hs : Function.Surjective q) (hn : NilKernel q)
    {ι : Type*} (s : Finset ι) (p : ι → S) (hp : CompleteAt s p 1) :
    ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
  classical
  obtain ⟨h1, h2, h3⟩ := hp
  have hc : CompleteOrthogonalIdempotents (fun i : s => p i) := by
    refine ⟨⟨fun i => h1 i i.2, ?_⟩, ?_⟩
    · intro i j hij
      exact h2 i i.2 j j.2 (fun h => hij (Subtype.ext h))
    · rw [Finset.sum_coe_sort s p]
      exact h3
  obtain ⟨e', he', hfe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker q
    (fun x hx => hn x (RingHom.mem_ker.mp hx)) hc (fun i => hs _)
  have hfe' : ∀ i : s, q (e' i) = p i := fun i => congr_fun hfe i
  refine ⟨fun i => if h : i ∈ s then e' ⟨i, h⟩ else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact he'.idem ⟨i, hi⟩
  · intro i hi j hj hij
    simp only [dif_pos hi, dif_pos hj]
    exact he'.ortho (fun h => hij (congrArg Subtype.val h))
  · rw [← Finset.sum_coe_sort s]
    rw [← he'.complete]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [dif_pos i.2]
  · intro i hi
    simp only [dif_pos hi]
    exact hfe' ⟨i, hi⟩

end OMA.P_mo_238155

theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ q ι s p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hq : CompleteAt s (fun i => q (p i)) 1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [← map_mul, h1 i hi]
      · intro i hi j hj hij
        rw [← map_mul, h2 i hi j hj hij, map_zero]
      · rw [← map_sum, h3, map_one]
    refine ⟨hq, s.filter (fun i => q (p i) ≠ 0), ?_, ?_, Finset.card_filter_le _ _⟩
    · intro i
      exact Finset.mem_filter
    · obtain ⟨g1, g2, g3⟩ := hq
      refine ⟨fun i hi => g1 i (Finset.mem_filter.mp hi).1,
        fun i hi j hj hij => g2 i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij, ?_⟩
      rw [Finset.sum_filter_ne_zero]
      exact g3
  · intro R S _ _ q hs hn
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      refine ⟨OMA.P_mo_238155.idem_zero q hn e he, ?_⟩
      constructor
      · intro hS a ha hsupp
        obtain ⟨hs1, hs2⟩ := hsupp
        have hqa : q a * q a = q a := by rw [← map_mul, ha]
        rcases hS (q a) hqa ⟨by rw [← map_mul, hs1], by rw [← map_mul, hs2]⟩ with h | h
        · left
          exact (OMA.P_mo_238155.idem_zero q hn a ha).mp h
        · right
          have hidem : (e - a) * (e - a) = e - a := by
            simp only [sub_mul, mul_sub, he, ha, hs1, hs2]
            abel
          have : q (e - a) = 0 := by rw [map_sub, h, sub_self]
          have := (OMA.P_mo_238155.idem_zero q hn _ hidem).mp this
          exact (sub_eq_zero.mp this).symm
      · intro hR b hb hsupp
        obtain ⟨hs1, hs2⟩ := hsupp
        obtain ⟨a, ha, hqa, ha1, ha2⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent q
          (fun x hx => hn x (RingHom.mem_ker.mp hx)) b (hs b) hb (1 - e)
          (IsIdempotentElem.one_sub he)
          (by rw [map_sub, map_one, mul_sub, mul_one, hs2, sub_self])
          (by rw [map_sub, map_one, sub_mul, one_mul, hs1, sub_self])
        have hae : a * e = a := by
          rw [mul_sub, mul_one, sub_eq_zero] at ha1
          exact ha1.symm
        have hea : e * a = a := by
          rw [sub_mul, one_mul, sub_eq_zero] at ha2
          exact ha2.symm
        rcases hR a ha ⟨hea, hae⟩ with h | h
        · left
          rw [← hqa, h, map_zero]
        · right
          rw [← hqa, h]
    · intro ι s
      constructor
      · rintro ⟨p, hp, hne⟩
        obtain ⟨h1, h2, h3⟩ := hp
        refine ⟨fun i => q (p i), ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i hi
          rw [← map_mul, h1 i hi]
        · intro i hi j hj hij
          rw [← map_mul, h2 i hi j hj hij, map_zero]
        · rw [← map_sum, h3, map_one]
        · intro i hi h
          exact hne i hi ((OMA.P_mo_238155.idem_zero q hn _ (h1 i hi)).mp h)
      · rintro ⟨p, hp, hne⟩
        obtain ⟨a, ha, hqa⟩ := OMA.P_mo_238155.lift_family q hs hn s p hp
        refine ⟨a, ha, ?_⟩
        intro i hi h
        apply hne i hi
        rw [← hqa i hi, h, map_zero]
    · intro ι s p hp
      exact OMA.P_mo_238155.lift_family q hs hn s p hp
  · refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [compose, Prod.ext_iff, ne_eq, Prod.fst_zero, Prod.snd_zero, Prod.fst_add,
      Prod.snd_add, Prod.mk.injEq]
    norm_num
