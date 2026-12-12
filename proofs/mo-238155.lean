import OMAStatements.S_mo_238155
import Mathlib

/-!
Part 1 pushes the family forward by the ring hom and drops the zero images.
Part 2 uses the Mathlib lifting of (complete orthogonal) idempotents along a ring hom
with nilpotent kernel; an idempotent in the kernel is zero.
Part 3 is a direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ q ι s p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hc : OMA.S_mo_238155.CompleteAt s (fun i => q (p i)) 1 :=
      ⟨fun i hi => by
          show q (p i) * q (p i) = q (p i)
          rw [← map_mul, h1 i hi],
        fun i hi j hj hij => by
          show q (p i) * q (p j) = 0
          rw [← map_mul, h2 i hi j hj hij, map_zero],
        by
          show ∑ i ∈ s, q (p i) = 1
          rw [← map_sum, h3, map_one]⟩
    classical
    refine ⟨hc, s.filter (fun i => q (p i) ≠ 0), fun i => Finset.mem_filter,
      ⟨fun i hi => hc.1 i (Finset.mem_filter.1 hi).1,
        fun i hi j hj hij => hc.2.1 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij,
        ?_⟩, Finset.card_filter_le _ _⟩
    show ∑ i ∈ s.filter (fun i => q (p i) ≠ 0), q (p i) = 1
    rw [Finset.sum_filter_ne_zero]
    exact hc.2.2
  · intro R S _ _ q hsurj hnil
    have F1 : ∀ e : R, e * e = e → q e = 0 → e = 0 := by
      intro e he hq
      obtain ⟨n, hn⟩ := hnil e hq
      have hpow : ∀ k : ℕ, e ^ (k + 1) = e := by
        intro k
        induction k with
        | zero => rw [zero_add, pow_one]
        | succ k ih => rw [pow_succ, ih, he]
      rw [← hpow n, pow_succ, hn, zero_mul]
    have hker : ∀ x ∈ RingHom.ker q, IsNilpotent x := fun x hx => hnil x (RingHom.mem_ker.1 hx)
    have hrange : ∀ y, y ∈ q.range := fun y => RingHom.mem_range.mpr (hsurj y)
    have lift : ∀ (ι : Type _) (s : Finset ι) (p : ι → S), OMA.S_mo_238155.CompleteAt s p 1 →
        ∃ a : ι → R, OMA.S_mo_238155.CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
      intro ι s p hp
      obtain ⟨h1, h2, h3⟩ := hp
      have hco : CompleteOrthogonalIdempotents (fun i : s => p i.1) :=
        ⟨⟨fun i => h1 i.1 i.2, fun i j hij => h2 i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))⟩,
          by
            show ∑ i : s, p i.1 = 1
            rw [Finset.sum_coe_sort s p]
            exact h3⟩
      obtain ⟨e', he'1, he'2⟩ :=
        CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker q hker hco (fun i => hrange _)
      classical
      refine ⟨fun i => if h : i ∈ s then e' ⟨i, h⟩ else 0, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i hi
        simp only [dif_pos hi]
        exact he'1.idem ⟨i, hi⟩
      · intro i hi j hj hij
        simp only [dif_pos hi, dif_pos hj]
        exact he'1.ortho (fun h => hij (congrArg Subtype.val h))
      · show ∑ i ∈ s, (if h : i ∈ s then e' ⟨i, h⟩ else 0) = 1
        rw [← Finset.sum_coe_sort s]
        exact (Finset.sum_congr rfl (fun i _ => dif_pos i.2)).trans he'1.complete
      · intro i hi
        simp only [dif_pos hi]
        exact congrFun he'2 ⟨i, hi⟩
    have part_a : ∀ e : R, e * e = e → (q e = 0 ↔ e = 0) ∧
        (OMA.S_mo_238155.NoFurtherSplit (q e) ↔ OMA.S_mo_238155.NoFurtherSplit e) := by
      intro e he
      refine ⟨⟨F1 e he, fun h => by rw [h, map_zero]⟩, ⟨fun hS a ha hsup => ?_, fun hR b hb hsup => ?_⟩⟩
      · obtain ⟨hea, hae⟩ := hsup
        rcases hS (q a) (by rw [← map_mul, ha]) ⟨by rw [← map_mul, hea], by rw [← map_mul, hae]⟩
          with h | h
        · exact Or.inl (F1 a ha h)
        · right
          have hid : (e - a) * (e - a) = e - a := by
            rw [mul_sub, sub_mul, sub_mul, he, hea, hae, ha, sub_self, sub_zero]
          have h0 := F1 (e - a) hid (by rw [map_sub, h, sub_self])
          exact (sub_eq_zero.1 h0).symm
      · obtain ⟨hqb, hbq⟩ := hsup
        have hone : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
        obtain ⟨a, ha, hqa, ha1, h1a⟩ :=
          exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent q hker b (hrange b) hb (1 - e) hone
            (by rw [map_sub, map_one, mul_sub, mul_one, hbq, sub_self])
            (by rw [map_sub, map_one, sub_mul, one_mul, hqb, sub_self])
        have hae : a * e = a := by
          rw [mul_sub, mul_one, sub_eq_zero] at ha1
          exact ha1.symm
        have hea : e * a = a := by
          rw [sub_mul, one_mul, sub_eq_zero] at h1a
          exact h1a.symm
        rcases hR a ha ⟨hea, hae⟩ with h | h
        · left
          rw [← hqa, h, map_zero]
        · right
          rw [← hqa, h]
    refine ⟨part_a, fun ι s => ⟨?_, ?_⟩, lift⟩
    · rintro ⟨p, ⟨h1, h2, h3⟩, hne⟩
      refine ⟨fun i => q (p i), ⟨fun i hi => by
          show q (p i) * q (p i) = q (p i)
          rw [← map_mul, h1 i hi],
        fun i hi j hj hij => by
          show q (p i) * q (p j) = 0
          rw [← map_mul, h2 i hi j hj hij, map_zero],
        by
          show ∑ i ∈ s, q (p i) = 1
          rw [← map_sum, h3, map_one]⟩, fun i hi h => hne i hi (F1 (p i) (h1 i hi) h)⟩
    · rintro ⟨p, hp, hne⟩
      obtain ⟨a, ha, hqa⟩ := lift ι s p hp
      exact ⟨a, ha, fun i hi h => hne i hi (by rw [← hqa i hi, h, map_zero])⟩
  · refine ⟨(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Prod.fst h
      norm_num at h'
    · intro h
      have h' := congrArg Prod.fst h
      norm_num at h'
    · simp only [OMA.S_mo_238155.compose]
      ext <;> norm_num
    · simp only [OMA.S_mo_238155.compose]
      ext <;> norm_num
    · simp only [OMA.S_mo_238155.compose]
      ext <;> norm_num
    · simp only [OMA.S_mo_238155.compose]
      ext <;> norm_num
    · ext <;> norm_num
