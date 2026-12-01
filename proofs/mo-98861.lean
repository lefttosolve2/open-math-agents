import OMAStatements.S_mo_98861

/-- A monochromatic arithmetic progression in `[0,N)`, indexed backwards. -/
private def BackAP {C : Type} (k N : ℕ) (c : ℕ → C) : Prop :=
  ∃ x, x < N ∧ ∃ d, 0 < d ∧ d ≤ N ∧
    ∀ j < k, ∃ y, y + j*d = x ∧ c y = c x

/-- Monochromatic arms of length `k` in at least `m` distinct colors.
The common focus `x` is not counted as part of any arm. -/
private def Fan {C : Type} (k m N : ℕ) (c : ℕ → C) : Prop :=
  ∃ x, x < N ∧ ∃ s : Finset C, m ≤ s.card ∧
    ∀ b ∈ s, ∃ d, 0 < d ∧
      ∀ j, 1 ≤ j → j ≤ k → ∃ y, y + j*d = x ∧ c y = b

private theorem blockAP {C : Type} {k M T a : ℕ} {c : ℕ → C}
    (ha : a + M ≤ T) (h : BackAP k M (fun n => c (a+n))) : BackAP k T c := by
  obtain ⟨x, hx, d, hd, hdM, H⟩ := h
  refine ⟨a+x, by omega, d, hd, by omega, ?_⟩
  intro j hj
  obtain ⟨y, hy, hc⟩ := H j hj
  exact ⟨a+y, by rw [Nat.add_assoc, hy], hc⟩

set_option maxHeartbeats 1000000 in
private theorem fanBound (k : ℕ) (hk : 0 < k)
    (ih : ∀ (C : Type) [Fintype C], ∃ N, 0 < N ∧ ∀ c : ℕ → C, BackAP k N c)
    (C : Type) [Fintype C] (m : ℕ) :
    ∃ N, 0 < N ∧ ∀ c : ℕ → C, BackAP (k+1) N c ∨ Fan k m N c := by
  classical
  induction m with
  | zero =>
    exact ⟨1, by decide, fun _ => Or.inr ⟨0, by decide, ∅, by simp, by simp⟩⟩
  | succ m hm =>
    obtain ⟨M, hM, HM⟩ := hm
    obtain ⟨L, hL, HL⟩ := ih (Fin M → C)
    refine ⟨(L+L)*M, Nat.mul_pos (by omega) hM, ?_⟩
    intro c
    -- Apply the shorter-progression theorem to the coloring of whole blocks.
    let blocks : ℕ → Fin M → C := fun a i => c (a*M+i.val)
    obtain ⟨p, hp, D, hD, hDL, Hblocks⟩ := HL blocks
    have hnext : p+D < L+L := by omega
    obtain ⟨q, hq, hqb⟩ := Hblocks (k-1) (by omega)
    have hq' : q < L := by omega
    have hsmall (a : ℕ) (ha : a < L+L) : a*M+M ≤ (L+L)*M := by
      calc
        a*M+M = (a+1)*M := by ring
        _ ≤ (L+L)*M := Nat.mul_le_mul_right _ (by omega)
    have backward (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) :
        ∃ a, a+j*D = p+D ∧ blocks a = blocks q := by
      obtain ⟨a, ha, hac⟩ := Hblocks (j-1) (by omega)
      have hj : (j-1)+1 = j := by omega
      have he := congrArg (fun n : ℕ => n*D) hj
      change ((j-1)+1)*D = j*D at he
      rw [Nat.add_mul, Nat.one_mul] at he
      exact ⟨a, by omega, hac.trans hqb.symm⟩
    rcases HM (fun n => c (q*M+n)) with hap | hfan
    · exact Or.inl (blockAP (hsmall q (by omega)) hap)
    obtain ⟨x, hx, s, hs, Hs⟩ := hfan
    let b₀ := c (q*M+x)
    by_cases hb : b₀ ∈ s
    · -- The focus completes the arm of its own color.
      obtain ⟨d, hd, Hd⟩ := Hs b₀ hb
      obtain ⟨y, hy, _⟩ := Hd 1 (by decide) (by omega)
      have hdx : d ≤ x := by simp at hy; omega
      apply Or.inl
      apply blockAP (hsmall q (by omega))
      refine ⟨x, hx, d, hd, by omega, ?_⟩
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        exact ⟨x, by simp, rfl⟩
      · exact Hd j (by omega) (by omega)
    · -- The old focuses form a new arm; the other arms are tilted across blocks.
      apply Or.inr
      refine ⟨(p+D)*M+x, ?_, insert b₀ s, ?_, ?_⟩
      · have h := hsmall (p+D) hnext
        omega
      · rw [Finset.card_insert_of_notMem hb]
        omega
      · intro b hb'
        rcases Finset.mem_insert.mp hb' with rfl | hb'
        · refine ⟨D*M, Nat.mul_pos hD hM, ?_⟩
          intro j hj₁ hj₂
          obtain ⟨a, hstep, hac⟩ := backward j hj₁ hj₂
          refine ⟨a*M+x, ?_, ?_⟩
          · calc
              a*M+x+j*(D*M) = (a+j*D)*M+x := by ring
              _ = _ := by rw [hstep]
          · exact congrFun hac ⟨x, hx⟩
        · obtain ⟨d, hd, Hd⟩ := Hs b hb'
          refine ⟨d+D*M, by omega, ?_⟩
          intro j hj₁ hj₂
          obtain ⟨a, hstep, hac⟩ := backward j hj₁ hj₂
          obtain ⟨y, hy, hyc⟩ := Hd j hj₁ hj₂
          have hyM : y < M := by omega
          refine ⟨a*M+y, ?_, ?_⟩
          · calc
              a*M+y+j*(d+D*M) = (a+j*D)*M+(y+j*d) := by ring
              _ = _ := by rw [hstep, hy]
          · exact (congrFun hac ⟨y, hyM⟩).trans hyc

/-- The finite van der Waerden theorem, by color focusing. -/
private theorem finiteAP : ∀ k : ℕ, 0 < k →
    ∀ (C : Type) [Fintype C], ∃ N, 0 < N ∧ ∀ c : ℕ → C, BackAP k N c := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ C inst
    by_cases hk : k = 0
    · subst k
      refine ⟨1, by decide, ?_⟩
      intro c
      refine ⟨0, by decide, 1, by decide, by decide, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst j
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨N, hN, H⟩ := fanBound k (by omega) (ih (by omega)) C (Fintype.card C+1)
      refine ⟨N, hN, ?_⟩
      intro c
      rcases H c with h | ⟨x, hx, s, hs, _⟩
      · exact h
      · have hcard := s.card_le_univ
        omega

open OMA.S_mo_98861 in
theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t hk _
  obtain ⟨M, hM, HM⟩ := finiteAP k (by omega) Bool
  refine ⟨M, ?_⟩
  intro N c b hno
  have hNM : N < M := by
    by_contra! hMN
    apply hno
    obtain ⟨x, hx, d, hd, _, H⟩ := HM (fun i => c (i+1))
    obtain ⟨a, ha, _⟩ := H (k-1) (by omega)
    refine ⟨fun i => a+i.val*d+1, d, c (x+1), ?_, ?_, ?_⟩
    · intro i j hij
      have h : i.val*d < j.val*d := Nat.mul_lt_mul_of_pos_right hij hd
      dsimp
      omega
    · intro i
      have hi := i.isLt
      obtain ⟨y, hy, hc⟩ := H (k-1-i.val) (by omega)
      have hsum : i.val*d + (k-1-i.val)*d = (k-1)*d := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have heq : a+i.val*d = y := by omega
      dsimp at hc ⊢
      rw [heq]
      exact ⟨by omega, by omega, hc⟩
    · intro i j hij
      right
      dsimp
      rw [hij, Nat.add_mul]
      simp only [Nat.one_mul]
      omega
  have hsub : starts N t c b ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega
