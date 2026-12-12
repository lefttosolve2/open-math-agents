import OMAStatements.S_mo_451965
import Mathlib

open OMA.S_mo_451965

theorem OMA.lemA (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ v : ℕ, ∃ k ≤ v, ∀ j ≤ v, j = k ∨ lt j k := by
  intro v
  induction v with
  | zero => exact ⟨0, le_refl _, fun j hj => Or.inl (by omega)⟩
  | succ v ih =>
    obtain ⟨k, hk, hall⟩ := ih
    rcases trichotomous_of lt k (v + 1) with h | h | h
    · refine ⟨v + 1, le_refl _, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (v + 1) with hj' | hj'
      · rcases hall j (by omega) with e | e
        · subst e; exact Or.inr h
        · exact Or.inr (trans_of lt e h)
      · exact Or.inl (by omega)
    · omega
    · refine ⟨k, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (v + 1) with hj' | hj'
      · exact hall j (by omega)
      · have : j = v + 1 := by omega
        subst this; exact Or.inr h

theorem OMA.lemC (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ v m : ℕ, nextVal lt v = some m → v < m := by
  intro v m hm
  unfold nextVal at hm
  split_ifs at hm with h
  · obtain ⟨k, hk, hall⟩ := OMA.lemA lt v
    have spec := @Nat.find_spec _ (fun _ => Classical.propDecidable _) h
    obtain ⟨l, hl, hlt⟩ := spec k hk
    have hm' := Option.some.inj hm
    rw [hm'] at hl
    by_contra hcon
    rcases hall l (by omega) with e | e
    · subst e; exact irrefl_of lt _ hlt
    · exact irrefl_of lt _ (trans_of lt hlt e)

theorem OMA.seq_le (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ n v : ℕ, seq lt n = some v → n ≤ v := by
  intro n
  induction n with
  | zero => intro v _; omega
  | succ n ih =>
    intro v hv
    have e : seq lt (n + 1) = (seq lt n).bind (nextVal lt) := rfl
    rw [e] at hv
    cases hs : seq lt n with
    | none => rw [hs] at hv; simp at hv
    | some u =>
      rw [hs] at hv
      have h1 := ih u hs
      have h2 := OMA.lemC lt u v hv
      omega

theorem OMA.solution : type_of% @OMA.S_mo_451965.main := by
  intro lt _
  constructor
  · intro hinf
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    have hnone : ∀ u, x ≤ u → nextVal lt u = none := by
      intro u hu
      unfold nextVal
      split_ifs with h
      · obtain ⟨m, hm⟩ := h
        obtain ⟨l, _, hl⟩ := hm x hu
        exact absurd hl (hx l)
      · rfl
    have hx1 : seq lt (x + 1) = none := by
      have e : seq lt (x + 1) = (seq lt x).bind (nextVal lt) := rfl
      rw [e]
      cases hs : seq lt x with
      | none => rfl
      | some u =>
        exact hnone u (OMA.seq_le lt x u hs)
    have hall : ∀ n, x + 1 ≤ n → seq lt n = none := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hx1
      | succ n _ ih =>
        have e : seq lt (n + 1) = (seq lt n).bind (nextVal lt) := rfl
        rw [e, ih]; rfl
    apply hinf
    apply ((Set.finite_Iio (x + 1)).image (fun n => (seq lt n).getD 0)).subset
    rintro v ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · by_contra hc
      simp only [Set.mem_Iio, not_lt] at hc
      rw [hall n hc] at hn
      simp at hn
    · simp [hn]
  · intro hmax
    have hB : ∀ v, ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l := by
      intro v
      obtain ⟨k, _, hall⟩ := OMA.lemA lt v
      obtain ⟨y, hy⟩ := hmax k
      refine ⟨y + 1, fun j hj => ⟨y, by omega, ?_⟩⟩
      rcases hall j hj with e | e
      · subst e; exact hy
      · exact trans_of lt e hy
    have hex : ∀ n, ∃ v, seq lt n = some v := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨u, hu⟩ := ih
        have e : seq lt (n + 1) = (seq lt n).bind (nextVal lt) := rfl
        rw [e, hu]
        show ∃ v, nextVal lt u = some v
        unfold nextVal
        rw [dif_pos (hB u)]
        exact ⟨_, rfl⟩
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB'⟩
    obtain ⟨v, hv⟩ := hex (B + 1)
    have h1 := hB' ⟨B + 1, hv⟩
    have h2 := OMA.seq_le lt (B + 1) v hv
    omega

