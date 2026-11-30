import OMAStatements.S_mo_70357

/-! Artem Kaznatcheev, MathOverflow 70357. For two certificates, count disjoint transversals and distribute incidences cyclically. -/
namespace OMA.S_mo_70357


theorem matchTwo {n : ℕ} (A B : Finset (Fin n)) (h : A.card ≤ B.card) :
    ∃ f : Fin n → Fin n, Set.InjOn f (A : Set (Fin n)) ∧
      (∀ x ∈ A, f x ∈ B) ∧ ∀ x ∈ A, f x ∈ A → f x = x := by
  classical
  have hc : (A \ B).card ≤ (B \ A).card := Finset.card_sdiff_le_card_sdiff_iff.mpr h
  obtain ⟨e⟩ : Nonempty ((↥(A \ B)) ↪ (↥(B \ A))) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hc)
  let f : Fin n → Fin n := fun x => if hx : x ∈ A \ B then (e ⟨x, hx⟩).val else x
  have ed (x : Fin n) (hx : x ∈ A \ B) : f x = (e ⟨x, hx⟩).val := by simp only [f, dif_pos hx]
  have stay (x : Fin n) (hx : x ∉ A \ B) : f x = x := by simp only [f, dif_neg hx]
  have rng (x : Fin n) (hx : x ∈ A \ B) : f x ∈ B \ A := by
    rw [ed x hx]; exact (e ⟨x, hx⟩).property
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    change x ∈ A at hx
    change y ∈ A at hy
    by_cases hxd : x ∈ A \ B
    · by_cases hyd : y ∈ A \ B
      · rw [ed x hxd, ed y hyd] at hxy
        have he := e.injective (Subtype.ext hxy : e ⟨x, hxd⟩ = e ⟨y, hyd⟩)
        exact congrArg Subtype.val he
      · rw [stay y hyd] at hxy
        exact False.elim ((Finset.mem_sdiff.mp (rng x hxd)).2 (hxy.symm ▸ hy))
    · by_cases hyd : y ∈ A \ B
      · rw [stay x hxd] at hxy
        exact False.elim ((Finset.mem_sdiff.mp (rng y hyd)).2 (hxy ▸ hx))
      · simpa only [stay x hxd, stay y hyd] using hxy
  · intro x hx
    by_cases hxd : x ∈ A \ B
    · exact (Finset.mem_sdiff.mp (rng x hxd)).1
    · rw [stay x hxd]; by_contra hn; exact hxd (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
  · intro x _ hfx
    by_cases hxd : x ∈ A \ B
    · exact False.elim ((Finset.mem_sdiff.mp (rng x hxd)).2 hfx)
    · exact stay x hxd


theorem balanced {m c d s : ℕ} (hm : 0 < m) (hd : d ≤ m) (hcap : c * d ≤ m * s) :
    ∃ R : Fin m → Finset (Fin c), (∀ i, (R i).card ≤ s) ∧
      ∀ x, d ≤ (Finset.univ.filter (fun i => x ∈ R i)).card := by
  classical
  by_cases hc : c = 0
  · subst c
    exact ⟨fun _ => ∅, fun _ => by simp, fun x => Fin.elim0 x⟩
  by_cases hz : d = 0
  · subst d
    exact ⟨fun _ => ∅, fun _ => by simp, fun _ => Nat.zero_le _⟩
  have hc' : 0 < c := Nat.pos_of_ne_zero hc
  have hd' : 0 < d := Nat.pos_of_ne_zero hz
  let label (i : Fin m) (j : Fin s) : Fin c :=
    ⟨((i.val + m * j.val) / d) % c, Nat.mod_lt _ hc'⟩
  let R (i : Fin m) : Finset (Fin c) := Finset.univ.image (label i)
  refine ⟨R, fun i => ?_, fun x => ?_⟩
  · simpa [R] using (Finset.card_image_le (f := label i) (s := Finset.univ))
  · let pos (k : Fin d) : ℕ := x.val * d + k.val
    let row (k : Fin d) : Fin m := ⟨pos k % m, Nat.mod_lt _ hm⟩
    have hmem (k : Fin d) : x ∈ R (row k) := by
      have hbound : pos k < c * d := calc
        pos k < x.val * d + d := Nat.add_lt_add_left k.isLt _
        _ = (x.val + 1) * d := by ring
        _ ≤ c * d := Nat.mul_le_mul_right d x.isLt
      have hj : pos k / m < s := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using lt_of_lt_of_le hbound hcap)
      refine Finset.mem_image.mpr ⟨⟨pos k / m, hj⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change (((pos k % m + m * (pos k / m)) / d) % c) = x.val
      rw [Nat.mod_add_div, show pos k / d = x.val from ?_, Nat.mod_eq_of_lt x.isLt]
      dsimp [pos]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd', Nat.div_eq_of_lt k.isLt, Nat.zero_add]
    have hinj : Function.Injective row := by
      intro k l h
      have eq : x.val * d + k.val ≡ x.val * d + l.val [MOD m] := congrArg Fin.val h
      have hmod := Nat.ModEq.add_left_cancel' (x.val * d) eq
      change k.val % m = l.val % m at hmod
      apply Fin.ext
      simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hd), Nat.mod_eq_of_lt (lt_of_lt_of_le l.isLt hd)] using hmod
    have cardle : (Finset.univ : Finset (Fin d)).card ≤
        (Finset.univ.filter (fun i => x ∈ R i)).card :=
      Finset.card_le_card_of_injOn row (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem k⟩) hinj.injOn
    simpa using cardle


theorem upperOne {n m t s : ℕ} (C : Finset (Fin n)) (hm : 0 < m)
    (ht : 0 < t) (htm : t ≤ m) (hc : C.card * (m-t+1) ≤ m*s) :
    ∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), t ≤ I.card → C ⊆ I.biUnion S := by
  classical
  obtain ⟨R, hsize, hcols⟩ := balanced (c := C.card) (d := m-t+1) hm (by omega) hc
  let e : Fin C.card ↪ Fin n := (C.orderEmbOfFin rfl).toEmbedding
  let S : Fin m → Finset (Fin n) := fun i => (R i).map e
  refine ⟨S, fun i => ?_, ?_⟩
  · simpa [S] using hsize i
  · intro I hI x hx
    have hx' : x ∈ Finset.univ.map e := by
      simpa only [e, Finset.map_orderEmbOfFin_univ] using hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx'
    by_contra hmiss
    have hsub : (Finset.univ.filter (fun i => j ∈ R i)) ⊆ Iᶜ := by
      intro i hi
      apply Finset.mem_compl.mpr
      intro hiI
      apply hmiss
      apply Finset.mem_biUnion.mpr
      exact ⟨i, hiI, Finset.mem_map.mpr ⟨j, (Finset.mem_filter.mp hi).2, rfl⟩⟩
    have hupper := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hupper
    have hlower := hcols j
    omega

theorem lowerTwo {m n t s : ℕ} (A B : Finset (Fin n)) (hab : A.card ≤ B.card) (htm : t ≤ m)
    (S : Fin m → Finset (Fin n)) (hs : ∀ i, (S i).card ≤ s)
    (hI : ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) :
    A.card * (m - t + 1) ≤ m * s := by
  classical
  obtain ⟨f, inj, memB, fixA⟩ := matchTwo A B hab
  let r : Fin n → Fin m → Prop := fun x i => x ∈ S i ∨ f x ∈ S i
  have hlo : ∀ x ∈ A, m - t + 1 ≤ (Finset.univ.bipartiteAbove r x).card := by
    intro x hx
    let H : Finset (Fin m) := Finset.univ.bipartiteAbove r x
    have hmH : H.card ≤ m := by simpa using Finset.card_le_univ H
    have less : Hᶜ.card < t := by
      by_contra! h
      obtain hA | hB := hI Hᶜ h
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hA hx)
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxi⟩)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hB (memB x hx))
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxi⟩)
    rw [Finset.card_compl, Fintype.card_fin] at less
    change m - t + 1 ≤ H.card
    omega
  have hhi : ∀ i ∈ (Finset.univ : Finset (Fin m)), (A.bipartiteBelow r i).card ≤ s := by
    intro i _
    let g : Fin n → Fin n := fun x => if x ∈ S i then x else f x
    apply le_trans (Finset.card_le_card_of_injOn g (t := S i) ?_ ?_) (hs i)
    · intro x hx
      obtain ⟨_, hh⟩ := Finset.mem_filter.mp hx
      change x ∈ S i ∨ f x ∈ S i at hh
      rcases hh with h | h
      · simp [g,h]
      · by_cases hx' : x ∈ S i <;> simp_all [g]
    · intro x hx y hy hxy
      have hxa := (Finset.mem_filter.mp hx).1
      have hya := (Finset.mem_filter.mp hy).1
      by_cases hx' : x ∈ S i <;> by_cases hy' : y ∈ S i <;> simp [g, hx', hy'] at hxy
      · exact hxy
      · have hfy : f y ∈ A := hxy ▸ hxa
        exact hxy.trans (fixA y hya hfy)
      · have hfx : f x ∈ A := hxy.symm ▸ hya
        exact (fixA x hxa hfx).symm.trans hxy
      · exact inj hxa hya hxy
  simpa using Finset.card_mul_le_card_mul r hlo hhi

end OMA.S_mo_70357

open OMA.S_mo_70357 in
theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  classical
  intro n m hn hm ε hε hh A B s
  let t := ⌈ε * (m : ℝ)⌉₊
  simp only [← Nat.ceil_le]
  change (∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧ ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔ (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m-t+1) ≤ m*s
  have htm : t ≤ m := Nat.ceil_le.mpr (by
    calc ε * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = m := one_mul _)
  constructor
  · rintro ⟨S,hs,hI⟩
    constructor
    · intro hzero
      simpa using hI ∅ (by simp [hzero])
    · rcases le_total A.card B.card with h | h
      · simpa [min_eq_left h] using lowerTwo A B h htm S hs hI
      · simpa [min_eq_right h] using lowerTwo B A h htm S hs (fun I h' => (hI I h').symm)
  · rintro ⟨hz,h⟩
    by_cases ht : t = 0
    · refine ⟨fun _ => ∅, by simp, ?_⟩
      rcases hz ht with hA | hB <;> simp [*]
    · rcases le_total A.card B.card with hAB | hBA
      · rw [min_eq_left hAB] at h
        obtain ⟨S,hs,hI⟩ := upperOne A hm (Nat.pos_of_ne_zero ht) htm h
        exact ⟨S,hs,fun I h' => Or.inl (hI I h')⟩
      · rw [min_eq_right hBA] at h
        obtain ⟨S,hs,hI⟩ := upperOne B hm (Nat.pos_of_ne_zero ht) htm h
        exact ⟨S,hs,fun I h' => Or.inr (hI I h')⟩
