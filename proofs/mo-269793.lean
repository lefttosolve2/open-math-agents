import OMAStatements.S_mo_269793

open OMA.S_mo_269793

def moCover {k : ℕ} (X : Tube k) (p : ZMod k) : Prop :=
  ∃ n : ℕ, n < (X.2 : ℕ) ∧ X.1 + (n : ZMod k) = p

lemma mo_end {k : ℕ} {X Y : Tube k} {n : ℕ}
    (h : ¬ HasExt Y X) (hn : n < (Y.2 : ℕ))
    (he : Y.1 + (n : ZMod k) = X.1 + ((X.2 : ℕ) : ZMod k)) :
    (X.2 : ℕ) ≤ n := by
  by_contra! hl
  apply h
  refine ⟨n + 1, by omega, by omega, by change n + 1 ≤ (Y.2 : ℕ); omega, ?_⟩
  change X.1 + ((X.2 : ℕ) : ZMod k) - ((n + 1 : ℕ) : ZMod k) = Y.1 - 1
  rw [← he, Nat.cast_add, Nat.cast_one]
  ring

lemma mo_start {k : ℕ} {X Y : Tube k} {n : ℕ}
    (h : ¬ HasExt X Y) (hle : (Y.2 : ℕ) ≤ (X.2 : ℕ))
    (hn : n < (Y.2 : ℕ)) (he : Y.1 + (n : ZMod k) = X.1) :
    Y.1 = X.1 := by
  by_cases hz : n = 0
  · simpa [hz] using he
  · exfalso
    apply h
    refine ⟨(Y.2 : ℕ) - n + 1, by omega, by omega,
      by change (Y.2 : ℕ) - n + 1 ≤ (X.2 : ℕ); omega, ?_⟩
    change Y.1 + ((Y.2 : ℕ) : ZMod k) -
      (((Y.2 : ℕ) - n + 1 : ℕ) : ZMod k) = X.1 - 1
    rw [Nat.cast_add, Nat.cast_sub hn.le, Nat.cast_one, ← he]
    ring

lemma mo_eq_of_indices {k : ℕ} {X Y : Tube k} {n m : ℕ}
    (h : ¬ HasExt X Y) (hlen : (Y.2 : ℕ) = (X.2 : ℕ))
    (hm : m < (Y.2 : ℕ)) (hnm : n ≤ m)
    (he : X.1 + (n : ZMod k) = Y.1 + (m : ZMod k)) :
    X = Y := by
  have he' : Y.1 + ((m - n : ℕ) : ZMod k) = X.1 := by
    rw [Nat.cast_sub hnm, ← add_sub_assoc, ← he, add_sub_cancel_right]
  have hs := mo_start h hlen.le (show m - n < (Y.2 : ℕ) by omega) he'
  exact Prod.ext hs.symm (Subtype.ext hlen.symm)

theorem OMA.solution : type_of% @OMA.S_mo_269793.main := by
  classical
  intro k hk S hr
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  by_cases hS : S.Nonempty
  · have hex : ∀ X : Tube k, ∃ p : ZMod k, X ∈ S → moCover X p ∧
          ∀ Y ∈ S, (Y.2 : ℕ) < (X.2 : ℕ) → ¬ moCover Y p := by
      intro X
      by_cases hX : X ∈ S
      · let T := S.filter fun Y => Y.1 = X.1 ∧ (Y.2 : ℕ) < (X.2 : ℕ)
        by_cases ht : T.Nonempty
        · obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image T (fun Y => (Y.2 : ℕ)) ht
          obtain ⟨hAS, heq, hlt⟩ := Finset.mem_filter.mp hA
          refine ⟨A.1 + ((A.2 : ℕ) : ZMod k), fun _ =>
            ⟨⟨(A.2 : ℕ), hlt, by rw [heq]⟩, ?_⟩⟩
          intro Y hY hYX hcov
          obtain ⟨n, hn, hnEq⟩ := hcov
          have hle := mo_end (hr Y hY A hAS) hn hnEq
          have hyx : Y.1 + ((n - (A.2 : ℕ) : ℕ) : ZMod k) = X.1 := by
            rw [Nat.cast_sub hle, ← heq, ← add_sub_assoc, hnEq, add_sub_cancel_right]
          have hsame := mo_start (hr X hX Y hY) hYX.le (by omega) hyx
          have hYT : Y ∈ T := Finset.mem_filter.mpr ⟨hY, hsame, hYX⟩
          have hyA := hmax Y hYT
          omega
        · refine ⟨X.1, fun _ => ⟨⟨0, X.2.pos, by simp⟩, ?_⟩⟩
          intro Y hY hYX hcov
          obtain ⟨n, hn, he⟩ := hcov
          have hs := mo_start (hr X hX Y hY) hYX.le hn he
          exact ht ⟨Y, Finset.mem_filter.mpr ⟨hY, hs, hYX⟩⟩
      · exact ⟨0, fun hm => (hX hm).elim⟩
    choose f hf using hex
    have hinj : Set.InjOn f (↑S : Set (Tube k)) := by
      intro X hX Y hY he
      change X ∈ S at hX
      change Y ∈ S at hY
      have hlen : (Y.2 : ℕ) = (X.2 : ℕ) := by
        rcases lt_trichotomy (Y.2 : ℕ) (X.2 : ℕ) with hl | hl | hl
        · exact ((hf X hX).2 Y hY hl (he.symm ▸ (hf Y hY).1)).elim
        · exact hl
        · exact ((hf Y hY).2 X hX hl (he ▸ (hf X hX).1)).elim
      obtain ⟨n, hn, hnEq⟩ := (hf X hX).1
      obtain ⟨m, hm, hmEq⟩ := (hf Y hY).1
      have hnm : X.1 + (n : ZMod k) = Y.1 + (m : ZMod k) :=
        hnEq.trans (he.trans hmEq.symm)
      rcases le_total n m with hle | hle
      · exact mo_eq_of_indices (hr X hX Y hY) hlen hm hle hnm
      · exact (mo_eq_of_indices (hr Y hY X hX) hlen.symm hn hle hnm.symm).symm
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S (fun Y => (Y.2 : ℕ)) hS
    let q : ZMod k := A.1 + ((A.2 : ℕ) : ZMod k)
    have hsub : S.image f ⊆ Finset.univ.erase q := by
      intro p hp
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro he
      obtain ⟨n, hn, hnEq⟩ := (hf Y hY).1
      have hle := mo_end (hr Y hY A hA) hn (hnEq.trans he)
      have hyA := hmax Y hY
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_iff.mpr hinj, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_univ, ZMod.card] at hc
    omega
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hS] using hk
