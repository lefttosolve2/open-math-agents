import OMAReductions.R_arxiv_2008_13232_R1

open OMA.S_arxiv_2008_13232
namespace OMA.R_arxiv_2008_13232_R1_H2_R1

private lemma mirrorSegment (α : List ℕ) (j : Fin α.reverse.length) :
    ∃ i : Fin α.length,
      i.val + j.val + 1 = α.length ∧
      (α.reverse.take j.val).sum + α.reverse.get j + (α.take i.val).sum = α.sum ∧
      α.reverse.get j = α.get i := by
  have hj : j.val < α.length := by simpa using j.isLt
  let i : Fin α.length := ⟨α.length - 1 - j.val, by omega⟩
  have hn : i.val + j.val + 1 = α.length := by dsimp [i]; omega
  have he : α.reverse.get j = α.get i := by
    simp only [List.get_eq_getElem, List.getElem_reverse]
    rfl
  have ht : α.length - j.val = i.val + 1 := by omega
  refine ⟨i, hn, ?_, he⟩
  rw [List.take_reverse, List.sum_reverse, ht, he]
  have hsum := congrArg List.sum (List.take_append_drop (i.val + 1) α)
  rw [List.sum_append, List.take_succ_eq_append_getElem (by exact i.isLt),
    List.sum_append] at hsum
  simp only [List.sum_cons, List.sum_nil, add_zero, List.get_eq_getElem] at hsum ⊢
  omega

private lemma reflectIdeal {α β : List ℕ} (hβ : β = α.reverse)
    {A : Finset (Vertex α)} {B : Finset (Vertex β)}
    (rel : ∀ (x : Vertex α) (y : Vertex β), x.val + y.val = α.sum →
      (y ∈ B ↔ if α.length % 2 = 0 then x ∈ A else x ∉ A))
    (hA : IsFenceIdeal α A) : IsFenceIdeal β B := by
  subst β
  intro j x y
  dsimp only
  intro hx hx' hy
  obtain ⟨i, hij, hsum, hget⟩ := mirrorSegment α j
  have hxBound := x.isLt
  have hyBound := y.isLt
  simp only [List.sum_reverse] at hxBound hyBound
  let X : Vertex α := ⟨α.sum - y.val, by omega⟩
  let Y : Vertex α := ⟨α.sum - x.val, by omega⟩
  have hX : (α.take i.val).sum ≤ X.val := by dsimp [X]; omega
  have hX' : X.val < (α.take i.val).sum + α.get i := by
    change α.sum - y.val < (α.take i.val).sum + α.get i
    omega
  have hY : Y.val = X.val + 1 := by dsimp [X, Y]; omega
  have h := hA i X Y hX hX' hY
  have rx := rel Y x (by dsimp [Y]; omega)
  have ry := rel X y (by dsimp [X]; omega)
  by_cases ha : α.length % 2 = 0
  · simp only [ha, if_true] at rx ry
    by_cases hj : j.val % 2 = 0
    · have hi : i.val % 2 ≠ 0 := by omega
      simp only [hi, hj, if_false, if_true] at h ⊢
      exact fun hyMem => rx.mpr (h (ry.mp hyMem))
    · have hi : i.val % 2 = 0 := by omega
      simp only [hi, hj, if_false, if_true] at h ⊢
      exact fun hxMem => ry.mpr (h (rx.mp hxMem))
  · simp only [ha, if_false] at rx ry
    by_cases hj : j.val % 2 = 0
    · have hi : i.val % 2 = 0 := by omega
      simp only [hi, hj, if_true] at h ⊢
      exact fun hyMem => rx.mpr fun hYMem => (ry.mp hyMem) (h hYMem)
    · have hi : i.val % 2 ≠ 0 := by omega
      simp only [hi, hj, if_false] at h ⊢
      exact fun hxMem => ry.mpr fun hXMem => (rx.mp hxMem) (h hXMem)

private lemma reflectChainsInput (α : List ℕ) :
    ∃ E : FenceIdeal α ≃ FenceIdeal α.reverse,
      (∀ A, (E A).val.card =
        if α.length % 2 = 0 then A.val.card else α.sum + 1 - A.val.card) ∧
      ∀ A B, (E A).val ⊆ (E B).val ↔
        if α.length % 2 = 0 then A.val ⊆ B.val else B.val ⊆ A.val := by
  classical
  let n := α.sum + 1
  let f : Vertex α ≃ Vertex α.reverse :=
    Fin.revPerm.trans (finCongr (by simp))
  have hf (x : Vertex α) : x.val + (f x).val = α.sum := by
    have hx := x.isLt
    change x.val + (n - (x.val + 1)) = α.sum
    dsimp [n]
    omega
  let comp : Finset (Vertex α) ≃ Finset (Vertex α) :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  let flip := if α.length % 2 = 0 then Equiv.refl _ else comp
  let e := flip.trans f.finsetCongr
  have mem (A : Finset (Vertex α)) (x : Vertex α) (y : Vertex α.reverse)
      (hxy : x.val + y.val = α.sum) :
      y ∈ e A ↔ if α.length % 2 = 0 then x ∈ A else x ∉ A := by
    have heq : y = f x := Fin.ext (by have := hf x; omega)
    subst y
    change f x ∈ (flip A).map f.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_apply_apply]
    by_cases h : α.length % 2 = 0
    · simp [flip, comp, h]
    · simp [flip, comp, h]
  have hpred (A : Finset (Vertex α)) : IsFenceIdeal α A ↔ IsFenceIdeal α.reverse (e A) := by
    refine ⟨reflectIdeal rfl (mem A), fun h => ?_⟩
    apply reflectIdeal (List.reverse_reverse α).symm ?_ h
    intro x y hxy
    have hsum := List.sum_reverse α
    have hm := mem A y x (by omega)
    simp only [List.length_reverse]
    by_cases hs : α.length % 2 = 0 <;> simp only [hs, if_true, if_false] at hm ⊢ <;> tauto
  let E : FenceIdeal α ≃ FenceIdeal α.reverse :=
    e.subtypeEquiv (fun A => hpred A)
  refine ⟨E, ?_, ?_⟩
  · intro A
    change ((flip A.val).map f.toEmbedding).card = _
    rw [Finset.card_map]
    by_cases h : α.length % 2 = 0
    · simp [flip, comp, h]
    · simp [flip, comp, h, Finset.card_compl, Fintype.card_fin]
  · intro A B
    change (flip A.val).map f.toEmbedding ⊆ (flip B.val).map f.toEmbedding ↔ _
    rw [Finset.map_subset_map]
    by_cases h : α.length % 2 = 0
    · simp [flip, comp, h]
    · simp [flip, comp, h]

private lemma reflectCentered {mid : List ℕ} {b : ℕ} (hb : 1 < b)
    (h : HasCenteredChains (1 :: (mid ++ [b]))) :
    HasCenteredChains (b :: (mid.reverse ++ [1])) := by
  let α := 1 :: (mid ++ [b])
  have hrev : α.reverse = b :: (mid.reverse ++ [1]) := by simp [α, List.reverse_cons]
  rw [← hrev]
  change HasCenteredChains α at h
  obtain ⟨E, cardE, incl⟩ := reflectChainsInput α
  obtain ⟨s, c, label, lo, hi, shift, chain, cover⟩ := h
  let n := α.sum + 1
  have hs1 : α.length ≠ 1 := by simp [α]
  have hs2 : α.reverse.length ≠ 1 := by simpa using hs1
  have first : α.headD 0 = 1 := rfl
  have last : (α.getLast?).getD 0 = b := by
    rw [List.getLast?_eq_head?_reverse, hrev]
    rfl
  have firstR : α.reverse.headD 0 = b := by simp [hrev]
  have lastR : (α.reverse.getLast?).getD 0 = 1 := by
    rw [List.getLast?_reverse]
    rfl
  have sumR : α.reverse.sum = α.sum := List.sum_reverse _
  have bound (A : FenceIdeal α) : A.val.card ≤ n := by
    simpa [n] using Finset.card_le_univ A.val
  let labelR (A : FenceIdeal α.reverse) := label (E.symm A)
  by_cases he : α.length % 2 = 0
  · have hs : s = -1 := by simpa [PrescribedShift, hs1, he] using shift
    refine ⟨s, c, labelR, lo, hi, ?_, ?_, ?_⟩
    · simp [PrescribedShift, hs1, he, hs]
    · intro A B hl hr
      obtain ⟨A, rfl⟩ := E.surjective A
      obtain ⟨B, rfl⟩ := E.surjective B
      simp only [labelR, Equiv.symm_apply_apply] at hl
      simp only [cardE, he, if_true] at hr
      exact (incl A B).mpr (by simpa only [he, if_true] using chain A B hl hr)
    · intro i
      obtain ⟨ordered, centered, covers⟩ := cover i
      refine ⟨ordered, by simpa only [sumR] using centered, fun k => ?_⟩
      rw [covers]
      constructor
      · rintro ⟨A, hA, hcard⟩
        exact ⟨E A, by simpa [labelR] using hA, by simpa [cardE, he] using hcard⟩
      · rintro ⟨A, hA, hcard⟩
        obtain ⟨A, rfl⟩ := E.surjective A
        exact ⟨A, by simpa [labelR] using hA, by simpa [cardE, he] using hcard⟩
  · have hs : s = 1 := by
      have hlt : ¬ b < 1 := by omega
      simpa only [PrescribedShift, hs1, he, if_false, first, last, gt_iff_lt, hlt, hb,
        if_true] using shift
    have leHi (i : Fin c) : hi i ≤ n := by
      obtain ⟨A, _, hcard⟩ := ((cover i).2.2 (hi i)).mp ⟨(cover i).1, le_rfl⟩
      exact hcard ▸ bound A
    refine ⟨-s, c, labelR, fun i => n - hi i, fun i => n - lo i, ?_, ?_, ?_⟩
    · have hr : ¬α.reverse.length % 2 = 0 := by simpa using he
      simp only [PrescribedShift, hs2, hr, if_false, firstR, lastR, gt_iff_lt, hb,
        if_true, hs]
    · intro A B hl hr
      obtain ⟨A, rfl⟩ := E.surjective A
      obtain ⟨B, rfl⟩ := E.surjective B
      simp only [labelR, Equiv.symm_apply_apply] at hl
      simp only [cardE, he, if_false] at hr
      change n - A.val.card ≤ n - B.val.card at hr
      exact (incl A B).mpr (by
        simp only [he, if_false]
        exact chain B A hl.symm (by have := bound A; have := bound B; omega))
    · intro i
      obtain ⟨ordered, centered, covers⟩ := cover i
      have hHi := leHi i
      have hLo : lo i ≤ n := ordered.trans hHi
      refine ⟨(show n - hi i ≤ n - lo i by omega), ?_, fun k => ?_⟩
      · simp only [sumR, Nat.cast_sub hHi, Nat.cast_sub hLo]
        dsimp [n]
        rcases centered with hc | hc
        · left; omega
        · right; omega
      · change (n - hi i ≤ k ∧ k ≤ n - lo i) ↔ _
        constructor
        · intro hk
          obtain ⟨A, hA, hcard⟩ := (covers (n-k)).mp (by omega)
          refine ⟨E A, by simpa [labelR] using hA, ?_⟩
          simp only [cardE, he, if_false]
          change n - A.val.card = k
          omega
        · rintro ⟨A, hA, hcard⟩
          obtain ⟨A, rfl⟩ := E.surjective A
          simp only [labelR, Equiv.symm_apply_apply] at hA
          simp only [cardE, he, if_false] at hcard
          change n - A.val.card = k at hcard
          have hk := (covers A.val.card).mpr ⟨A, hA, rfl⟩
          omega


private lemma oneSegment (a : ℕ) : HasCenteredChains [a] := by
  let n := a + 1
  have down (A : FenceIdeal [a]) (d : ℕ) (x y : Vertex [a])
      (hxy : y.val = x.val + d) (hy : y ∈ A.val) : x ∈ A.val := by
    induction d generalizing x y with
    | zero =>
      have he : x = y := Fin.ext (by omega)
      exact he ▸ hy
    | succ d ih =>
      let z : Vertex [a] := ⟨y.val - 1, by have := y.isLt; omega⟩
      have hz : z.val + 1 = y.val := by dsimp [z]; omega
      have hza : z.val < a := by
        have hyLt : y.val < a + 1 := y.isLt
        omega
      have below := A.property ⟨0, by simp⟩ z y (by simp) (by simpa using hza) hz.symm
      have hzA : z ∈ A.val := by simpa using below hy
      exact ih x z (by omega) hzA
  refine ⟨0, 1, fun _ => 0, fun _ => 0, fun _ => n, ?_, ?_, ?_⟩
  · simp [PrescribedShift]
  · intro A B _ cardAB
    by_cases h : A.val ⊆ B.val
    · exact h
    · obtain ⟨z, hzA, hzB⟩ := Finset.not_subset.mp h
      have hBA : B.val ⊆ A.val := by
        intro x hxB
        have hxz : x.val ≤ z.val := by
          by_contra! hn
          exact hzB (down B (x.val-z.val) z x (by omega) hxB)
        exact down A (z.val-x.val) x z (by omega) hzA
      rw [Finset.eq_of_subset_of_card_le hBA cardAB]
  · intro i
    refine ⟨Nat.zero_le _, Or.inl (by simp [n]), ?_⟩
    intro k
    constructor
    · intro hk
      change 0 ≤ k ∧ k ≤ n at hk
      have labelEq : (0 : Fin 1) = i := Subsingleton.elim _ _
      by_cases hlt : k < n
      · let b : Vertex [a] := ⟨k, hlt⟩
        have ideal : IsFenceIdeal [a] (Finset.Iio b) := by
          intro j x y _ _ hxy
          have jBound : j.val < 1 := j.isLt
          have hj : j.val = 0 := by omega
          simp only [hj, Nat.zero_mod, if_true, Finset.mem_Iio, Fin.lt_def]
          omega
        exact ⟨⟨Finset.Iio b, ideal⟩, labelEq, Fin.card_Iio b⟩
      · have hkN : k = n := by omega
        have ideal : IsFenceIdeal [a] Finset.univ := by
          intro j x y _ _ _
          simp
        exact ⟨⟨Finset.univ, ideal⟩, labelEq, by simp [hkN, n]⟩
    · rintro ⟨A, _, rfl⟩
      exact ⟨Nat.zero_le _, by simpa [n] using Finset.card_le_univ A.val⟩

/-- Even-segment fences with a unit first segment. -/
def H1 : Prop :=
  ∀ (mid : List ℕ) (b : ℕ), 0 < b → (∀ t ∈ mid, 0 < t) →
    mid.length % 2 = 0 → HasCenteredChains (1 :: (mid ++ [b]))

/-- Odd-segment fences with a unit first segment, omitting the solved exceptional fence. -/
def H2 : Prop :=
  ∀ (mid : List ℕ) (b : ℕ), 0 < b → (∀ t ∈ mid, 0 < t) →
    mid.length % 2 = 1 → (1 :: (mid ++ [b]) : List ℕ) ≠ [1,1,1,1,1,1,1] →
    HasCenteredChains (1 :: (mid ++ [b]))

theorem main : H1 → H2 → OMA.R_arxiv_2008_13232_R1.H2 := by
  intro even odd
  have firstUnit (mid : List ℕ) (b : ℕ) (pb : 0 < b) (pm : ∀ t ∈ mid, 0 < t)
      (other : (1 :: (mid ++ [b]) : List ℕ) ≠ [1,1,1,1,1,1,1]) :
      HasCenteredChains (1 :: (mid ++ [b])) := by
    by_cases h : mid.length % 2 = 0
    · exact even mid b pb pm h
    · exact odd mid b pb pm (by omega) other
  intro α nonempty positive other unit
  cases α with
  | nil => exact (nonempty rfl).elim
  | cons a tail =>
    rcases tail.eq_nil_or_concat' with rfl | ⟨mid, b, rfl⟩
    · exact oneSegment a
    have pa := positive a (by simp)
    have pb := positive b (by simp)
    have pm : ∀ t ∈ mid, 0 < t := fun t ht => positive t (by simp [ht])
    rcases unit a mid b rfl with rfl | rfl
    · exact firstUnit mid b pb pm (other 1 le_rfl)
    by_cases ha : a = 1
    · subst a
      exact firstUnit mid 1 pb pm (other 1 le_rfl)
    have big : 1 < a := by omega
    have otherR : (1 :: (mid.reverse ++ [a]) : List ℕ) ≠ [1,1,1,1,1,1,1] := by
      intro h
      have h' := congrArg (fun l : List ℕ => l.reverse.headD 0) h
      simp [List.reverse_cons] at h'
      exact ha h'
    simpa only [List.reverse_reverse] using
      reflectCentered big (firstUnit mid.reverse a pa (by simpa using pm) otherR)

end OMA.R_arxiv_2008_13232_R1_H2_R1
