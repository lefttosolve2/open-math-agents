import OMAStatements.S_mo_296195

-- Problem: A bi-modal logic related to determinacy
-- Upstream: formal-conjectures statements/mo-296195.lean:0 (declaration OMA.S_mo_296195.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_296195

private def buildPrefix (step : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => buildPrefix step n ++ [step (buildPrefix step n)]

private def playOf (step : List ℕ → ℕ) : Play :=
  fun n => step (buildPrefix step n)

private lemma hist_playOf (step : List ℕ → ℕ) (n : ℕ) :
    hist (playOf step) n = buildPrefix step n := by
  induction n with
  | zero => simp [hist, buildPrefix]
  | succ m ih =>
    unfold hist
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.coe_castSucc, Fin.val_last]
    change hist (playOf step) m ++ [playOf step m] = buildPrefix step m ++ [step (buildPrefix step m)]
    rw [ih]
    rfl

private lemma playOf_eq (step : List ℕ → ℕ) (n : ℕ) :
    playOf step n = step (hist (playOf step) n) := by
  rw [hist_playOf]
  rfl

private lemma exists_outcome_with_first (r0 r1 : Rule)
    (hr0 : ∀ h, (r0 h).Nonempty) (hr1 : ∀ h, (r1 h).Nonempty)
    (k : ℕ) (hk : k ∈ r0 []) :
    ∃ x : Play, x ∈ Allowed false r0 ∧ x ∈ Allowed true r1 ∧ x 0 = k := by
  classical
  let step : List ℕ → ℕ := fun h =>
    if h = [] then k
    else if turn h.length then (hr1 h).choose else (hr0 h).choose
  refine ⟨playOf step, ?_, ?_, ?_⟩
  · intro n hn
    rw [playOf_eq]
    have hlen : (hist (playOf step) n).length = n := by simp [hist]
    dsimp only [step]
    by_cases hnil : hist (playOf step) n = []
    · rw [if_pos hnil, hnil]
      exact hk
    · rw [if_neg hnil, hlen, hn]
      simp only [Bool.false_eq_true, ite_false]
      exact (hr0 _).choose_spec
  · intro n hn
    rw [playOf_eq]
    have hlen : (hist (playOf step) n).length = n := by simp [hist]
    have hne : hist (playOf step) n ≠ [] := by
      intro hnil
      have : n = 0 := by rw [← hlen, hnil]; rfl
      subst this
      simp [turn] at hn
    dsimp only [step]
    rw [if_neg hne, hlen, hn]
    simp only [ite_true]
    exact (hr1 _).choose_spec
  · rw [playOf_eq]
    have h0 : hist (playOf step) 0 = [] := by simp [hist]
    simp [step, h0]

private inductive St where
  | win | lose | both
  deriving DecidableEq

private def evalSt : Formula → St → Prop
  | .win, s => s = .win
  | .lose, s => s = .lose
  | .bot, _ => False
  | .imp a b, s => evalSt a s → evalSt b s
  | .box true a, s => evalSt a s
  | .box false a, .win => evalSt a .win
  | .box false a, .lose => evalSt a .lose
  | .box false a, .both => evalSt a .win ∧ evalSt a .lose ∧ evalSt a .both

private noncomputable def stOf (W L : World → Prop) (q : World) : St := by
  classical
  exact if W q then .win else if L q then .lose else .both

private lemma refines_refl (i : Bool) (q : World) : Refines i q q := by
  cases i <;> simp [Refines]

private lemma holds_iff_evalSt (W L : World → Prop)
    (hdisj : ∀ q, ¬ (W q ∧ L q))
    (href1 : ∀ q r, Refines true q r → (W r ↔ W q) ∧ (L r ↔ L q))
    (hupW : ∀ q r, Refines false q r → W q → W r)
    (hupL : ∀ q r, Refines false q r → L q → L r)
    (hreach : ∀ q, ¬ W q → ¬ L q →
      (∃ r, Refines false q r ∧ W r) ∧ (∃ r, Refines false q r ∧ L r)) :
    ∀ a q, Holds W L a q ↔ evalSt a (stOf W L q) := by
  classical
  have hst_win : ∀ q, stOf W L q = .win ↔ W q := by
    intro q
    unfold stOf
    by_cases hW : W q
    · simp [hW]
    · by_cases hL : L q <;> simp [hW, hL]
  have hst_lose : ∀ q, stOf W L q = .lose ↔ L q := by
    intro q
    unfold stOf
    by_cases hW : W q
    · have hL : ¬ L q := fun h => hdisj q ⟨hW, h⟩
      simp [hW, hL]
    · by_cases hL : L q <;> simp [hW, hL]
  have hst_both : ∀ q, stOf W L q = .both ↔ ¬ W q ∧ ¬ L q := by
    intro q
    unfold stOf
    by_cases hW : W q
    · simp [hW]
    · by_cases hL : L q <;> simp [hW, hL]
  intro a
  induction a with
  | win =>
    intro q
    exact (hst_win q).symm
  | lose =>
    intro q
    exact (hst_lose q).symm
  | bot =>
    intro q
    rfl
  | imp a b iha ihb =>
    intro q
    simp only [Holds, evalSt, iha q, ihb q]
  | box i a ih =>
    intro q
    cases i with
    | true =>
      simp only [Holds, evalSt]
      constructor
      · intro h
        exact (ih q).mp (h q (refines_refl true q))
      · intro h r hqr
        rw [ih r]
        have hst : stOf W L r = stOf W L q := by
          have ⟨hW, hL⟩ := href1 q r hqr
          unfold stOf
          simp only [hW, hL]
        rw [hst]
        exact h
    | false =>
      simp only [Holds]
      cases hs : stOf W L q with
      | win =>
        have hWq : W q := (hst_win q).mp hs
        simp only [evalSt]
        constructor
        · intro h
          have := (ih q).mp (h q (refines_refl false q))
          rwa [hs] at this
        · intro h r hqr
          rw [ih r]
          have hWr : W r := hupW q r hqr hWq
          rw [(hst_win r).mpr hWr]
          exact h
      | lose =>
        have hLq : L q := (hst_lose q).mp hs
        simp only [evalSt]
        constructor
        · intro h
          have := (ih q).mp (h q (refines_refl false q))
          rwa [hs] at this
        · intro h r hqr
          rw [ih r]
          have hLr : L r := hupL q r hqr hLq
          rw [(hst_lose r).mpr hLr]
          exact h
      | both =>
        have ⟨hnW, hnL⟩ := (hst_both q).mp hs
        simp only [evalSt]
        constructor
        · intro h
          obtain ⟨⟨rw_, hrw, hWrw⟩, ⟨rl_, hrl, hLrl⟩⟩ := hreach q hnW hnL
          refine ⟨?_, ?_, ?_⟩
          · have := (ih rw_).mp (h rw_ hrw)
            rwa [(hst_win rw_).mpr hWrw] at this
          · have := (ih rl_).mp (h rl_ hrl)
            rwa [(hst_lose rl_).mpr hLrl] at this
          · have := (ih q).mp (h q (refines_refl false q))
            rwa [hs] at this
        · rintro ⟨hw, hl, hb⟩ r _
          rw [ih r]
          cases stOf W L r with
          | win => exact hw
          | lose => exact hl
          | both => exact hb

private def constQuasi (i : Bool) (c : ℕ) : Quasi i :=
  ⟨Allowed i (fun _ => {c}), fun _ => {c}, fun _ => ⟨c, rfl⟩, rfl⟩

private def univQuasi (i : Bool) : Quasi i :=
  ⟨Allowed i (fun _ => Set.univ), fun _ => Set.univ, fun _ => ⟨0, trivial⟩, rfl⟩

private def G0 : Set Play := {x | x 0 = 0}

private def W0 (q : World) : Prop := ∀ x ∈ q.1.val, x 1 = 0 → x 2 = 0
private def L0 (q : World) : Prop := ∀ x ∈ q.1.val, x 1 = 0 → x 2 ≠ 0

private lemma wins_G0_iff (q : World) : Wins G0 q ↔ ∀ x ∈ q.1.val, x 0 = 0 := by
  constructor
  · intro h x hx
    obtain ⟨r0, hr0, heq0⟩ := q.1.property
    obtain ⟨r1, hr1, heq1⟩ := q.2.property
    rw [heq0] at hx
    have hx0 : x 0 ∈ r0 [] := by
      have := hx 0 (by simp [turn])
      simpa [hist] using this
    obtain ⟨y, hy0, hy1, hy_first⟩ := exists_outcome_with_first r0 r1 hr0 hr1 (x 0) hx0
    have hy_out : y ∈ Outcomes q := by
      refine ⟨?_, ?_⟩
      · rwa [heq0]
      · rwa [heq1]
    have hyG : y 0 = 0 := h hy_out
    rwa [hy_first] at hyG
  · intro h x hx
    exact h x hx.1

private lemma loses_G0_iff (q : World) : Loses G0 q ↔ ∀ x ∈ q.1.val, x 0 ≠ 0 := by
  constructor
  · intro h x hx
    obtain ⟨r0, hr0, heq0⟩ := q.1.property
    obtain ⟨r1, hr1, heq1⟩ := q.2.property
    rw [heq0] at hx
    have hx0 : x 0 ∈ r0 [] := by
      have := hx 0 (by simp [turn])
      simpa [hist] using this
    obtain ⟨y, hy0, hy1, hy_first⟩ := exists_outcome_with_first r0 r1 hr0 hr1 (x 0) hx0
    have hy_out : y ∈ Outcomes q := by
      refine ⟨?_, ?_⟩
      · rwa [heq0]
      · rwa [heq1]
    have hyG : y 0 ≠ 0 := h hy_out
    rwa [hy_first] at hyG
  · intro h x hx
    exact h x hx.1

private lemma exists_play_x1_zero (s0 : Quasi false) :
    ∃ x ∈ s0.val, x 1 = 0 := by
  obtain ⟨r0, hr0, heq0⟩ := s0.property
  let r1 : Rule := fun _ => {0}
  obtain ⟨x, hx0, hx1, _⟩ := exists_outcome_with_first r0 r1 hr0 (fun _ => ⟨0, rfl⟩)
    (hr0 []).choose (hr0 []).choose_spec
  refine ⟨x, ?_, ?_⟩
  · rwa [heq0]
  · exact hx1 1 (by simp [turn])

private lemma not_gameValuation_W0_L0 : ¬ GameValuation W0 L0 := by
  rintro ⟨G', hG'⟩
  let s1 : Quasi true := constQuasi true 1
  let s0A : Quasi false := constQuasi false 0
  let r0B : Rule := fun h => if h = [0, 0] then {1} else {0}
  have hr0B : ∀ h, (r0B h).Nonempty := by
    intro h
    dsimp only [r0B]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  let s0B : Quasi false := ⟨Allowed false r0B, r0B, hr0B, rfl⟩
  have hout : Outcomes (s0A, s1) = Outcomes (s0B, s1) := by
    ext x
    constructor
    · rintro ⟨hxA, hx1⟩
      refine ⟨?_, hx1⟩
      have hx1_eq : x 1 = 1 := hx1 1 (by simp [turn])
      intro n hn
      have hne : hist x n ≠ [0, 0] := by
        intro heq
        have hlen : n = 2 := by
          have := congrArg List.length heq
          simpa [hist] using this
        subst hlen
        have h2 : [x 0, x 1] = [0, 0] := by simpa [hist, List.ofFn_succ] using heq
        have hx1_0 : x 1 = 0 := by injection h2 with _ htail; injection htail
        omega
      dsimp only [r0B]
      rw [if_neg hne]
      exact hxA n hn
    · rintro ⟨hxB, hx1⟩
      refine ⟨?_, hx1⟩
      have hx1_eq : x 1 = 1 := hx1 1 (by simp [turn])
      intro n hn
      have hne : hist x n ≠ [0, 0] := by
        intro heq
        have hlen : n = 2 := by
          have := congrArg List.length heq
          simpa [hist] using this
        subst hlen
        have h2 : [x 0, x 1] = [0, 0] := by simpa [hist, List.ofFn_succ] using heq
        have hx1_0 : x 1 = 0 := by injection h2 with _ htail; injection htail
        omega
      have hB := hxB n hn
      dsimp only [r0B] at hB
      rwa [if_neg hne] at hB
  have hWA : W0 (s0A, s1) := by
    intro x hx _
    exact hx 2 (by simp [turn])
  have hnotWB : ¬ W0 (s0B, s1) := by
    intro hWB
    let z : Play := fun n => if n = 2 then 1 else 0
    have hzB : z ∈ s0B.val := by
      intro n _
      dsimp only [r0B]
      by_cases hn2 : n = 2
      · subst hn2
        have hh2 : hist z 2 = [0, 0] := by simp [hist, List.ofFn_succ, z]
        rw [if_pos hh2]
        simp [z]
      · have hne : hist z n ≠ [0, 0] := by
          intro heq
          have := congrArg List.length heq
          simp [hist] at this
          exact hn2 this
        rw [if_neg hne]
        simp [z, hn2]
    have hz2 : z 2 = 0 := hWB z hzB (by simp [z])
    simp [z] at hz2
  have hiffA := (hG' (s0A, s1)).1
  have hiffB := (hG' (s0B, s1)).1
  have hwinEq : Wins G' (s0A, s1) ↔ Wins G' (s0B, s1) := by
    simp only [Wins, hout]
  exact hnotWB (hiffB.mpr (hwinEq.mp (hiffA.mp hWA)))

theorem OMA.solution : type_of% @OMA.S_mo_296195.main := by
  classical
  refine ⟨G0, W0, L0, not_gameValuation_W0_L0, ?_⟩
  have hG_eval : ∀ a q, Holds (Wins G0) (Loses G0) a q ↔ evalSt a (stOf (Wins G0) (Loses G0) q) := by
    apply holds_iff_evalSt
    · intro q ⟨hW, hL⟩
      obtain ⟨x, hx, _⟩ := exists_play_x1_zero q.1
      exact (loses_G0_iff q).mp hL x hx ((wins_G0_iff q).mp hW x hx)
    · intro q r hqr
      have h1 : r.1 = q.1 := by simpa [Refines] using hqr.1
      simp only [wins_G0_iff, loses_G0_iff, h1, and_self]
    · intro q r hqr hW
      have hsub : r.1.val ⊆ q.1.val := by simpa [Refines] using hqr.1
      exact (wins_G0_iff r).mpr (fun x hx => (wins_G0_iff q).mp hW x (hsub hx))
    · intro q r hqr hL
      have hsub : r.1.val ⊆ q.1.val := by simpa [Refines] using hqr.1
      exact (loses_G0_iff r).mpr (fun x hx => (loses_G0_iff q).mp hL x (hsub hx))
    · intro q hnW hnL
      obtain ⟨r0, hr0, heq0⟩ := q.1.property
      have hexW : ∃ x ∈ q.1.val, x 0 = 0 := by
        by_contra hall
        apply hnL
        exact (loses_G0_iff q).mpr (fun x hx hx0 => hall ⟨x, hx, hx0⟩)
      have hexL : ∃ y ∈ q.1.val, y 0 ≠ 0 := by
        by_contra hall
        apply hnW
        exact (wins_G0_iff q).mpr (fun y hy => by_contra fun hy0 => hall ⟨y, hy, hy0⟩)
      obtain ⟨x, hx, hx0⟩ := hexW
      obtain ⟨y, hy, hy0⟩ := hexL
      rw [heq0] at hx hy
      have hx0_mem : 0 ∈ r0 [] := by
        have := hx 0 (by simp [turn])
        simpa [hist, hx0] using this
      have hy0_mem : y 0 ∈ r0 [] := by
        have := hy 0 (by simp [turn])
        simpa [hist] using this
      let rW : Rule := fun h => if h = [] then {0} else r0 h
      let rL : Rule := fun h => if h = [] then {y 0} else r0 h
      have hrW : ∀ h, (rW h).Nonempty := fun h => by
        dsimp only [rW]; split_ifs; exact ⟨0, rfl⟩; exact hr0 h
      have hrL : ∀ h, (rL h).Nonempty := fun h => by
        dsimp only [rL]; split_ifs; exact ⟨y 0, rfl⟩; exact hr0 h
      let sW : Quasi false := ⟨Allowed false rW, rW, hrW, rfl⟩
      let sL : Quasi false := ⟨Allowed false rL, rL, hrL, rfl⟩
      refine ⟨⟨(sW, q.2), ?_, ?_⟩, ⟨(sL, q.2), ?_, ?_⟩⟩
      · refine ⟨?_, rfl⟩
        rw [heq0]
        intro z hz n hn
        have hz' := hz n hn
        dsimp only [rW] at hz'
        split_ifs at hz' with hnil
        · rw [hnil, Set.mem_singleton_iff.mp hz']
          exact hx0_mem
        · exact hz'
      · exact (wins_G0_iff (sW, q.2)).mpr (fun z hz => by
          have := hz 0 (by simp [turn])
          simpa [sW, rW, hist] using this)
      · refine ⟨?_, rfl⟩
        rw [heq0]
        intro z hz n hn
        have hz' := hz n hn
        dsimp only [rL] at hz'
        split_ifs at hz' with hnil
        · rw [hnil, Set.mem_singleton_iff.mp hz']
          exact hy0_mem
        · exact hz'
      · exact (loses_G0_iff (sL, q.2)).mpr (fun z hz => by
          have h0 : z 0 = y 0 := by
            have := hz 0 (by simp [turn])
            simpa [sL, rL, hist] using this
          rwa [h0])
  have hW_eval : ∀ a q, Holds W0 L0 a q ↔ evalSt a (stOf W0 L0 q) := by
    apply holds_iff_evalSt
    · intro q ⟨hW, hL⟩
      obtain ⟨x, hx, hx1⟩ := exists_play_x1_zero q.1
      exact hL x hx hx1 (hW x hx hx1)
    · intro q r hqr
      have h1 : r.1 = q.1 := by simpa [Refines] using hqr.1
      simp only [W0, L0, h1, and_self]
    · intro q r hqr hW x hx hx1
      have hsub : r.1.val ⊆ q.1.val := by simpa [Refines] using hqr.1
      exact hW x (hsub hx) hx1
    · intro q r hqr hL x hx hx1
      have hsub : r.1.val ⊆ q.1.val := by simpa [Refines] using hqr.1
      exact hL x (hsub hx) hx1
    · intro q hnW hnL
      obtain ⟨r0, hr0, heq0⟩ := q.1.property
      have hexW : ∃ x ∈ q.1.val, x 1 = 0 ∧ x 2 = 0 := by
        by_contra hall
        apply hnL
        intro x hx hx1 hx2
        exact hall ⟨x, hx, hx1, hx2⟩
      have hexL : ∃ y ∈ q.1.val, y 1 = 0 ∧ y 2 ≠ 0 := by
        by_contra hall
        apply hnW
        intro y hy hy1
        by_contra hy2
        exact hall ⟨y, hy, hy1, hy2⟩
      obtain ⟨x, hx, hx1, hx2⟩ := hexW
      obtain ⟨y, hy, hy1, hy2⟩ := hexL
      rw [heq0] at hx hy
      have hx0_mem : x 0 ∈ r0 [] := by
        have := hx 0 (by simp [turn]); simpa [hist] using this
      have hx2_mem : 0 ∈ r0 [x 0, 0] := by
        have := hx 2 (by simp [turn]); simpa [hist, List.ofFn_succ, hx1, hx2] using this
      have hy0_mem : y 0 ∈ r0 [] := by
        have := hy 0 (by simp [turn]); simpa [hist] using this
      have hy2_mem : y 2 ∈ r0 [y 0, 0] := by
        have := hy 2 (by simp [turn]); simpa [hist, List.ofFn_succ, hy1] using this
      let rW : Rule := fun h => if h = [] then {x 0} else if h = [x 0, 0] then {0} else r0 h
      let rL : Rule := fun h => if h = [] then {y 0} else if h = [y 0, 0] then {y 2} else r0 h
      have hrW : ∀ h, (rW h).Nonempty := fun h => by
        dsimp only [rW]; split_ifs; exact ⟨x 0, rfl⟩; exact ⟨0, rfl⟩; exact hr0 h
      have hrL : ∀ h, (rL h).Nonempty := fun h => by
        dsimp only [rL]; split_ifs; exact ⟨y 0, rfl⟩; exact ⟨y 2, rfl⟩; exact hr0 h
      let sW : Quasi false := ⟨Allowed false rW, rW, hrW, rfl⟩
      let sL : Quasi false := ⟨Allowed false rL, rL, hrL, rfl⟩
      refine ⟨⟨(sW, q.2), ?_, ?_⟩, ⟨(sL, q.2), ?_, ?_⟩⟩
      · refine ⟨?_, rfl⟩
        rw [heq0]
        intro z hz n hn
        have hz' := hz n hn
        dsimp only [rW] at hz'
        split_ifs at hz' with h1 h2
        · rw [h1, Set.mem_singleton_iff.mp hz']; exact hx0_mem
        · rw [h2, Set.mem_singleton_iff.mp hz']; exact hx2_mem
        · exact hz'
      · intro z hz hz1
        have hz0 : z 0 = x 0 := by
          have := hz 0 (by simp [turn]); simpa [sW, rW, hist] using this
        have := hz 2 (by simp [turn])
        have hh2 : hist z 2 = [x 0, 0] := by simp [hist, List.ofFn_succ, hz0, hz1]
        simpa [sW, rW, hh2] using this
      · refine ⟨?_, rfl⟩
        rw [heq0]
        intro z hz n hn
        have hz' := hz n hn
        dsimp only [rL] at hz'
        split_ifs at hz' with h1 h2
        · rw [h1, Set.mem_singleton_iff.mp hz']; exact hy0_mem
        · rw [h2, Set.mem_singleton_iff.mp hz']; exact hy2_mem
        · exact hz'
      · intro z hz hz1
        have hz0 : z 0 = y 0 := by
          have := hz 0 (by simp [turn]); simpa [sL, rL, hist] using this
        have := hz 2 (by simp [turn])
        have hh2 : hist z 2 = [y 0, 0] := by simp [hist, List.ofFn_succ, hz0, hz1]
        have hz2 : z 2 = y 2 := by simpa [sL, rL, hh2] using this
        rwa [hz2]
  have hsurjG : ∀ s : St, ∃ q : World, stOf (Wins G0) (Loses G0) q = s := by
    intro s
    cases s with
    | win =>
      refine ⟨(constQuasi false 0, constQuasi true 0), ?_⟩
      have hW : Wins G0 (constQuasi false 0, constQuasi true 0) :=
        (wins_G0_iff _).mpr (fun x hx => hx 0 (by simp [turn]))
      simp [stOf, hW]
    | lose =>
      refine ⟨(constQuasi false 1, constQuasi true 0), ?_⟩
      have hL : Loses G0 (constQuasi false 1, constQuasi true 0) :=
        (loses_G0_iff _).mpr (fun x hx => by
          have h0 : x 0 = 1 := hx 0 (by simp [turn])
          omega)
      have hnotW : ¬ Wins G0 (constQuasi false 1, constQuasi true 0) := by
        intro hW
        obtain ⟨x, hx, _⟩ := exists_play_x1_zero (constQuasi false 1)
        exact (loses_G0_iff _).mp hL x hx ((wins_G0_iff _).mp hW x hx)
      simp [stOf, hnotW, hL]
    | both =>
      refine ⟨(univQuasi false, constQuasi true 0), ?_⟩
      have hnotW : ¬ Wins G0 (univQuasi false, constQuasi true 0) := by
        intro hW
        have h1 : (fun _ : ℕ => 1) ∈ (univQuasi false).val := fun _ _ => trivial
        have := (wins_G0_iff _).mp hW (fun _ => 1) h1
        norm_num at this
      have hnotL : ¬ Loses G0 (univQuasi false, constQuasi true 0) := by
        intro hL
        have h0 : (fun _ : ℕ => 0) ∈ (univQuasi false).val := fun _ _ => trivial
        exact (loses_G0_iff _).mp hL (fun _ => 0) h0 rfl
      simp [stOf, hnotW, hnotL]
  have hsurjW : ∀ s : St, ∃ q : World, stOf W0 L0 q = s := by
    intro s
    cases s with
    | win =>
      refine ⟨(constQuasi false 0, constQuasi true 0), ?_⟩
      have hW : W0 (constQuasi false 0, constQuasi true 0) :=
        fun x hx _ => hx 2 (by simp [turn])
      simp [stOf, hW]
    | lose =>
      refine ⟨(constQuasi false 1, constQuasi true 0), ?_⟩
      have hL : L0 (constQuasi false 1, constQuasi true 0) := by
        intro x hx _
        have h2 : x 2 = 1 := hx 2 (by simp [turn])
        omega
      have hnotW : ¬ W0 (constQuasi false 1, constQuasi true 0) := by
        intro hW
        obtain ⟨x, hx, hx1⟩ := exists_play_x1_zero (constQuasi false 1)
        exact hL x hx hx1 (hW x hx hx1)
      simp [stOf, hnotW, hL]
    | both =>
      refine ⟨(univQuasi false, constQuasi true 0), ?_⟩
      have hnotW : ¬ W0 (univQuasi false, constQuasi true 0) := by
        intro hW
        have h1 : (fun n : ℕ => if n = 2 then 1 else 0) ∈ (univQuasi false).val := fun _ _ => trivial
        have := hW (fun n => if n = 2 then 1 else 0) h1 (by simp)
        simp at this
      have hnotL : ¬ L0 (univQuasi false, constQuasi true 0) := by
        intro hL
        have h0 : (fun _ : ℕ => 0) ∈ (univQuasi false).val := fun _ _ => trivial
        exact hL (fun _ => 0) h0 rfl rfl
      simp [stOf, hnotW, hnotL]
  intro a
  constructor
  · intro h q
    rw [hG_eval a q]
    obtain ⟨q', hq'⟩ := hsurjW (stOf (Wins G0) (Loses G0) q)
    rw [← hq']
    exact (hW_eval a q').mp (h q')
  · intro h q
    rw [hW_eval a q]
    obtain ⟨q', hq'⟩ := hsurjG (stOf W0 L0 q)
    rw [← hq']
    exact (hG_eval a q').mp (h q')
