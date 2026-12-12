import OMAStatements.S_mo_206746

open OMA.S_mo_206746

private lemma box_acyclic {p q s : ℤ} (hne : s ≠ q - p) (v : ℤ → Bool × Bool × Bool × Bool)
    (hv : InBoxAs p q s v) (hcyc : ∀ k, boxDiff v k = boxZero) :
    ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k := by
  refine ⟨fun k =>
    match v k with
    | (_, true, _, false) => (true, false, false, false)
    | (_, true, _, true) => (true, true, false, false)
    | (_, false, _, false) => (false, false, false, false)
    | (_, false, _, true) =>
      if q - k ≤ s then (false, true, false, false) else (false, false, true, false),
    ?_, ?_⟩
  · intro k
    have hvk := hv k
    have hck := hcyc k
    dsimp only [boxDiff] at hck
    dsimp only
    rcases h : v k with ⟨ca, cb, cc, ce⟩
    rw [h] at hvk hck
    simp only [boxZero, Prod.mk.injEq] at hck
    rcases hck with ⟨_, rfl, _, hxor⟩
    have hcbcc : cb = cc := by
      cases cb <;> cases cc <;> simp at hxor ⊢
    subst hcbcc
    cases cb <;> cases ce
    · exact ⟨fun h => by contradiction, fun h => by contradiction,
        fun h => by contradiction, fun h => by contradiction⟩
    · dsimp only
      split
      · rename_i hqks
        exact ⟨fun h => by contradiction, fun _ => ⟨(hvk.2.2.2 rfl).1, hqks⟩,
          fun h => by contradiction, fun h => by contradiction⟩
      · rename_i hqks
        have he := hvk.2.2.2 rfl
        exact ⟨fun h => by contradiction, fun h => by contradiction,
          fun _ => ⟨by omega, he.2⟩, fun h => by contradiction⟩
    · have hb := hvk.2.1 rfl
      have hc := hvk.2.2.1 rfl
      exact ⟨fun _ => ⟨hc.1, hb.2⟩, fun h => by contradiction,
        fun h => by contradiction, fun h => by contradiction⟩
    · have hb := hvk.2.1 rfl
      have hc := hvk.2.2.1 rfl
      exact ⟨fun _ => ⟨hc.1, hb.2⟩, fun _ => hb,
        fun h => by contradiction, fun h => by contradiction⟩
  · intro k
    have hck := hcyc k
    dsimp only [boxDiff] at hck ⊢
    rcases h : v k with ⟨ca, cb, cc, ce⟩
    rw [h] at hck
    simp only [boxZero, Prod.mk.injEq] at hck
    rcases hck with ⟨_, rfl, _, hxor⟩
    have hcbcc : cb = cc := by
      cases cb <;> cases cc <;> simp at hxor ⊢
    subst hcbcc
    cases cb <;> cases ce
    · rfl
    · dsimp only
      split <;> rfl
    · rfl
    · rfl

private lemma box_torsion {p q s : ℤ} (heq : s = q - p) :
    InBoxAs p q s (torsionCycle p) ∧
    (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
    (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
    (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k) := by
  subst heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [torsionCycle]
    split
    · rename_i hk
      subst hk
      exact ⟨fun h => by contradiction, fun h => by contradiction,
        fun h => by contradiction, fun _ => ⟨by omega, by omega⟩⟩
    · exact ⟨fun h => by contradiction, fun h => by contradiction,
        fun h => by contradiction, fun h => by contradiction⟩
  · intro k
    dsimp only [boxDiff, torsionCycle]
    split <;> rfl
  · rintro ⟨w, hw, hdiff⟩
    have hwk := hw (p - 1)
    have hdk := hdiff (p - 1)
    dsimp only [boxDiff] at hdk
    rcases h : w (p - 1) with ⟨ca, cb, cc, ce⟩
    rw [h] at hwk hdk
    simp only [torsionCycle, ↓reduceIte, Prod.mk.injEq] at hdk
    rcases hdk with ⟨_, _, _, hxor⟩
    cases cb <;> cases cc
    · simp at hxor
    · have hc := hwk.2.2.1 rfl
      omega
    · have hb := hwk.2.1 rfl
      omega
    · simp at hxor
  · refine ⟨fun k => if k = p then (false, true, false, false) else boxZero, ?_, ?_⟩
    · intro k
      dsimp only
      split
      · rename_i hk
        subst hk
        exact ⟨fun h => by contradiction, fun _ => ⟨by omega, by omega⟩,
          fun h => by contradiction, fun h => by contradiction⟩
      · exact ⟨fun h => by contradiction, fun h => by contradiction,
          fun h => by contradiction, fun h => by contradiction⟩
    · intro k
      dsimp only [boxDiff, uShift, torsionCycle]
      by_cases hk : k = p
      · subst hk
        simp
      · have hk' : k - 1 ≠ p - 1 := by omega
        simp [hk, hk', boxZero]

theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q s v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rcases v k with ⟨ca, cb, cc, ce⟩
      simp only [boxDiff, boxZero, Bool.xor_self]
    · intro k
      rfl
    · intro hv k
      have hvk := hv k
      dsimp only [boxDiff]
      rcases h : v k with ⟨ca, cb, cc, ce⟩
      rw [h] at hvk
      refine ⟨fun h => by contradiction, ?_, ?_, ?_⟩
      · intro hca
        have ha := hvk.1 hca
        exact ⟨by omega, ha.2⟩
      · intro hca
        have ha := hvk.1 hca
        exact ⟨ha.1, by omega⟩
      · intro hxor
        cases cb <;> cases cc
        · simp at hxor
        · have hc := hvk.2.2.1 rfl
          exact ⟨by omega, hc.2⟩
        · have hb := hvk.2.1 rfl
          exact ⟨hb.1, by omega⟩
        · simp at hxor
    · intro hv k
      have hvk := hv (k - 1)
      dsimp only [uShift]
      exact ⟨fun h => by have := hvk.1 h; exact ⟨by omega, by omega⟩,
        fun h => by have := hvk.2.1 h; exact ⟨by omega, by omega⟩,
        fun h => by have := hvk.2.2.1 h; exact ⟨by omega, by omega⟩,
        fun h => by have := hvk.2.2.2 h; exact ⟨by omega, by omega⟩⟩
  · intro p q s
    exact ⟨fun hne v hv hcyc => box_acyclic hne v hv hcyc, fun heq => box_torsion heq⟩
  · intro s x
    constructor
    · intro hx k hk
      have h := hx (k - 1) hk
      exact ⟨by omega, by omega⟩
    · intro h0 k
      have h := h0 (k + 1)
      dsimp only [uShift] at h
      have hk : k + 1 - 1 = k := by omega
      rwa [hk] at h
  · refine ⟨?_, ?_, ?_⟩
    · intro v1 v2 hv1 hc1 hv2 hc2
      exact ⟨box_acyclic (by omega) v1 hv1 hc1, box_acyclic (by omega) v2 hv2 hc2⟩
    · exact box_torsion (by omega)
    · exact box_torsion (by omega)
