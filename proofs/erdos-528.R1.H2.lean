import OMAReductions.R_erdos_528_R1

-- Step erdos-528.R1.H2: hypothesis H2 of reduction erdos-528.R1
-- Credit: @ryanchard
-- Proof: lower bound by the injective family of monotone walks with steps e_(c t)
-- (coordinate sum at time i equals i, so they are self-avoiding); upper bound by the
-- injective step-sequence map into non-backtracking sequences of unit steps, counted
-- by induction (2k first choices, then at most 2k - 1 per step).

namespace OMA.Erdos528Counts

open Finset OMA.S_erdos_528

/-- The 2k unit steps of ℤ^k. -/
def U (k : ℕ) : Finset (Fin k → ℤ) :=
  (univ : Finset (Fin k × Bool)).image
    (fun p => Pi.single p.1 (if p.2 then (1 : ℤ) else -1))

lemma card_U (k : ℕ) : (U k).card = 2 * k := by
  unfold U
  rw [card_image_of_injective]
  · simp [Fintype.card_prod, Fintype.card_bool]; ring
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have hab : a = a' := by
      by_contra hne
      have := congrFun h a
      simp [hne] at this
      split_ifs at this <;> omega
    subst hab
    have := congrFun h a
    simp at this
    cases b <;> cases b' <;> simp_all

lemma neg_mem_U {k : ℕ} {u : Fin k → ℤ} (hu : u ∈ U k) : -u ∈ U k := by
  unfold U at *
  rw [mem_image] at *
  obtain ⟨⟨a, b⟩, -, rfl⟩ := hu
  refine ⟨⟨a, !b⟩, mem_univ _, ?_⟩
  ext j
  by_cases h : j = a
  · subst h; cases b <;> simp
  · simp [Pi.single_apply, h]

lemma mem_U {k : ℕ} (e : Fin k → ℤ) (he : ∑ j, |e j| = 1) : e ∈ U k := by
  have hex : ∃ a, e a ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at he
  obtain ⟨a, ha⟩ := hex
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin k)) (fun j => |e j|) (mem_univ a)
  rw [he] at hsplit
  have hnn : 0 ≤ ∑ j ∈ univ.erase a, |e j| := sum_nonneg (fun j _ => abs_nonneg _)
  have hpos : 0 < |e a| := abs_pos.mpr ha
  have hrest : ∑ j ∈ univ.erase a, |e j| = 0 := by omega
  have hea : |e a| = 1 := by omega
  have hzero : ∀ j, j ≠ a → e j = 0 := by
    intro j hj
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (e j))).mp hrest j
      (mem_erase.mpr ⟨hj, mem_univ _⟩)
    exact abs_eq_zero.mp this
  unfold U
  rw [mem_image]
  rcases abs_eq (zero_le_one) |>.mp hea with h1 | h1
  · refine ⟨⟨a, true⟩, mem_univ _, ?_⟩
    ext j
    by_cases hj : j = a
    · subst hj; simp [h1]
    · simp [Pi.single_apply, hj, hzero j hj]
  · refine ⟨⟨a, false⟩, mem_univ _, ?_⟩
    ext j
    by_cases hj : j = a
    · subst hj; simp [h1]
    · simp [Pi.single_apply, hj, hzero j hj]

/-- Non-backtracking step sequences. -/
def NB (k n : ℕ) : Finset (Fin n → (Fin k → ℤ)) :=
  (Fintype.piFinset fun _ : Fin n => U k).filter
    (fun d => ∀ i j : Fin n, j.val = i.val + 1 → d j ≠ -d i)

lemma card_NB (k n : ℕ) (hk : 1 ≤ k) : (NB k (n + 1)).card ≤ 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero =>
    calc (NB k (0 + 1)).card ≤ (Fintype.piFinset fun _ : Fin (0 + 1) => U k).card :=
          card_filter_le _ _
      _ = 2 * k * (2 * k - 1) ^ 0 := by simp [Fintype.card_piFinset, card_U]
  | succ n ih =>
    have hsub : NB k (n + 1 + 1) ⊆ (NB k (n + 1)).biUnion
        (fun d => ((U k).erase (-d (Fin.last n))).image (fun u => Fin.snoc d u)) := by
      intro e he
      simp only [NB, mem_filter, Fintype.mem_piFinset] at he
      rw [mem_biUnion]
      refine ⟨Fin.init e, ?_, ?_⟩
      · simp only [NB, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => he.1 _, ?_⟩
        intro i j hij
        exact he.2 i.castSucc j.castSucc (by simpa using hij)
      · rw [mem_image]
        refine ⟨e (Fin.last (n + 1)), mem_erase.mpr ⟨?_, he.1 _⟩, Fin.snoc_init_self e⟩
        exact he.2 (Fin.last n).castSucc (Fin.last (n + 1)) (by simp)
    calc (NB k (n + 1 + 1)).card
        ≤ ∑ d ∈ NB k (n + 1), (((U k).erase (-d (Fin.last n))).image
            (fun u => (Fin.snoc d u : Fin (n + 1 + 1) → (Fin k → ℤ)))).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ d ∈ NB k (n + 1), (2 * k - 1) := by
          apply sum_le_sum
          intro d hd
          refine card_image_le.trans ?_
          have hdl : d (Fin.last n) ∈ U k := by
            simp only [NB, mem_filter, Fintype.mem_piFinset] at hd
            exact hd.1 _
          rw [card_erase_of_mem (neg_mem_U hdl), card_U]
      _ = (NB k (n + 1)).card * (2 * k - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * k * (2 * k - 1) ^ n * (2 * k - 1) := Nat.mul_le_mul_right _ ih
      _ = 2 * k * (2 * k - 1) ^ (n + 1) := by ring

/-- Step sequence of a walk. -/
def Δ {k n : ℕ} (w : Fin (n + 1) → (Fin k → ℤ)) : Fin n → (Fin k → ℤ) :=
  fun i => w i.succ - w i.castSucc

lemma Δ_mem {k n : ℕ} {w : Fin (n + 1) → (Fin k → ℤ)} (hw : IsSelfAvoidingWalk n k w) :
    Δ w ∈ NB k n := by
  simp only [NB, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => mem_U _ (by simpa [Δ] using hw.2.1 i), ?_⟩
  intro i j hij h
  have hc : j.castSucc = i.succ := Fin.ext (by simp [hij])
  have h2 : w j.succ = w i.castSucc := by
    have := h
    simp only [Δ, hc] at this
    have := congrArg (· + w i.succ) this
    simp only [sub_add_cancel, neg_sub] at this
    rw [this]
  have := congrArg Fin.val (hw.2.2 h2)
  simp at this
  omega

lemma Δ_injOn {k n : ℕ} :
    Set.InjOn (Δ (k := k) (n := n)) {w | IsSelfAvoidingWalk n k w} := by
  intro w hw w' hw' h
  have key : ∀ m (hm : m < n + 1), w ⟨m, hm⟩ = w' ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact hw.1.trans hw'.1.symm
    | succ m ih =>
      intro hm
      have h1 := congrFun h ⟨m, by omega⟩
      simp only [Δ] at h1
      have e1 : (⟨m + 1, hm⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).succ := rfl
      have e2 : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).castSucc := rfl
      rw [e1]
      have := ih (by omega)
      rw [e2] at this
      have h3 := congrArg (· + w (⟨m, by omega⟩ : Fin n).castSucc) h1
      simp only [sub_add_cancel] at h3
      rw [h3, this]; abel
  funext i
  exact key i.val i.isLt

lemma walks_finite (k n : ℕ) : {w | IsSelfAvoidingWalk n k w}.Finite := by
  apply Set.Finite.of_finite_image _ Δ_injOn
  apply (NB k n).finite_toSet.subset
  rintro _ ⟨w, hw, rfl⟩
  exact Δ_mem hw

lemma f_le_NB (k n : ℕ) : f n k ≤ (NB k n).card := by
  unfold f
  rw [← Set.ncard_image_of_injOn Δ_injOn, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (NB k n).finite_toSet
  rintro _ ⟨w, hw, rfl⟩
  exact Δ_mem hw

/-- The monotone walk with steps `e_{c t}`. -/
def P {k n : ℕ} (c : Fin n → Fin k) (i : Fin (n + 1)) : Fin k → ℤ :=
  ∑ t ∈ univ.filter (fun t : Fin n => t.val < i.val), Pi.single (c t) (1 : ℤ)

lemma P_succ {k n : ℕ} (c : Fin n → Fin k) (i : Fin n) :
    P c i.succ = P c i.castSucc + Pi.single (c i) 1 := by
  have : univ.filter (fun t : Fin n => t.val < i.succ.val) =
      insert i (univ.filter (fun t : Fin n => t.val < i.castSucc.val)) := by
    ext t; simp [Fin.ext_iff]; omega
  rw [P, P, this, sum_insert (by simp), add_comm]

lemma sum_single {k : ℕ} (a : Fin k) : ∑ j, (Pi.single a (1 : ℤ) : Fin k → ℤ) j = 1 := by
  simp [Pi.single_apply]

lemma P_walk {k n : ℕ} (c : Fin n → Fin k) : IsSelfAvoidingWalk n k (P c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [P]
  · intro i
    rw [P_succ]
    simp only [Pi.add_apply, add_sub_cancel_left]
    have habs : ∀ x : Fin k, |(Pi.single (c i) (1 : ℤ) : Fin k → ℤ) x| =
        (Pi.single (c i) (1 : ℤ) : Fin k → ℤ) x := by
      intro x
      by_cases hx : x = c i
      · subst hx; simp
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => habs x)]
    exact sum_single _
  · have hS : ∀ m (hm : m < n + 1), ∑ j, P c ⟨m, hm⟩ j = m := by
      intro m
      induction m with
      | zero => intro hm; simp [P]
      | succ m ih =>
        intro hm
        have e1 : (⟨m + 1, hm⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).succ := rfl
        have e2 : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).castSucc := rfl
        rw [e1, P_succ, ← e2]
        simp only [Pi.add_apply, sum_add_distrib, sum_single, ih (by omega)]
        push_cast; ring
    intro a b h
    have ha := hS a.val a.isLt
    have hb := hS b.val b.isLt
    have : (a.val : ℤ) = b.val := by
      rw [← ha, ← hb]
      exact congrArg (fun v => ∑ j, v j) h
    exact Fin.ext (by exact_mod_cast this)

lemma P_inj {k n : ℕ} : Function.Injective (P (k := k) (n := n)) := by
  intro c c' h
  funext i
  have h1 := P_succ c i
  have h2 := P_succ c' i
  rw [h] at h1
  have h3 : (Pi.single (c i) (1 : ℤ) : Fin k → ℤ) = Pi.single (c' i) 1 := by
    have := h1.symm.trans h2
    exact add_left_cancel this
  by_contra hne
  have := congrFun h3 (c i)
  simp [Ne.symm hne] at this

lemma pow_le_f (k n : ℕ) : k ^ n ≤ f n k := by
  unfold f
  have : k ^ n = (Set.range (P (k := k) (n := n))).ncard := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ P_inj, Set.ncard_univ]
    simp
  rw [this]
  apply Set.ncard_le_ncard _ (walks_finite k n)
  rintro _ ⟨c, rfl⟩
  exact P_walk c

end OMA.Erdos528Counts

open OMA.Erdos528Counts in
theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  refine ⟨by exact_mod_cast pow_le_f k n, ?_⟩
  have h := (f_le_NB k (n + 1)).trans (card_NB k n hk)
  have hc : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hc]
  exact_mod_cast h
