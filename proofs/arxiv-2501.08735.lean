import OMAStatements.S_arxiv_2501_08735

-- Proof against a statement another account has sent (pull request 131328); not merged yet.

open OMA.S_arxiv_2501_08735

lemma OMA.arx250108735_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hc : IsRedBlueDColouring G d c) (x : V) (S : Finset V)
    (hS : ∀ y ∈ S, c y ≠ c x → G.Adj x y) (t : Bool) (hx : c x = t) :
    (S.filter (fun y => c y = !t)).card ≤ d := by
  obtain ⟨_, _, hd⟩ := hc
  refine le_trans (Finset.card_le_card ?_) (hd x)
  intro y hy
  rw [Finset.mem_filter] at hy
  have hne : c y ≠ c x := by
    rw [hy.2, hx]; cases t <;> simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hS y hy.1 hne, hne⟩

lemma OMA.arx250108735_split {V : Type} (c : V → Bool) (S : Finset V) :
    (S.filter (fun y => c y = true)).card + (S.filter (fun y => c y = false)).card = S.card := by
  have := Finset.card_filter_add_card_filter_not (s := S) (fun y => c y = true)
  simpa using this

lemma OMA.arx250108735_pos {V : Type} (c : V → Bool) (S : Finset V) (v : V) (hv : v ∈ S) :
    0 < (S.filter (fun y => c y = c v)).card :=
  Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd1 hc
  have B := OMA.arx250108735_bound G d c hc
  constructor
  · intro r K hr hK v hv w hw
    by_contra hvw
    have hadj : ∀ x ∈ K, ∀ y ∈ K, c y ≠ c x → G.Adj x y := by
      intro x hx y hy hne
      exact hK.isClique hx hy (fun h => hne (h ▸ rfl))
    have hcard := OMA.arx250108735_split c K
    rw [hK.card_eq] at hcard
    have pv := OMA.arx250108735_pos c K v hv
    have pw := OMA.arx250108735_pos c K w hw
    have bv := B v K (hadj v hv) (c v) rfl
    have bw := B w K (hadj w hw) (c w) rfl
    cases hcv : c v <;> cases hcw : c w <;> simp_all <;> omega
  · intro r s A Bs hAB hA hB hcomp hmin hmax v hv w hw
    by_contra hvw
    have hAadj : ∀ x ∈ A, ∀ y ∈ Bs, c y ≠ c x → G.Adj x y := fun x hx y hy _ => hcomp x hx y hy
    have hBadj : ∀ x ∈ Bs, ∀ y ∈ A, c y ≠ c x → G.Adj x y := fun x hx y hy _ => (hcomp y hy x hx).symm
    have sA := OMA.arx250108735_split c A
    have sB := OMA.arx250108735_split c Bs
    rw [hA] at sA
    rw [hB] at sB
    -- facts: a colour present in A bounds the other colour in Bs, and conversely
    have fA : ∀ t : Bool, 0 < (A.filter (fun y => c y = t)).card →
        (Bs.filter (fun y => c y = !t)).card ≤ d := by
      intro t ht
      obtain ⟨x, hx⟩ := Finset.card_pos.mp ht
      rw [Finset.mem_filter] at hx
      exact B x Bs (hAadj x hx.1) t hx.2
    have fB : ∀ t : Bool, 0 < (Bs.filter (fun y => c y = t)).card →
        (A.filter (fun y => c y = !t)).card ≤ d := by
      intro t ht
      obtain ⟨x, hx⟩ := Finset.card_pos.mp ht
      rw [Finset.mem_filter] at hx
      exact B x A (hBadj x hx.1) t hx.2
    have fAt := fA true
    have fAf := fA false
    have fBt := fB true
    have fBf := fB false
    simp only [Bool.not_true, Bool.not_false] at fAt fAf fBt fBf
    have gAt : (A.filter (fun y => c y = true)).card = 0 ∨ (Bs.filter (fun y => c y = false)).card ≤ d := by
      rcases Nat.eq_zero_or_pos (A.filter (fun y => c y = true)).card with h | h
      · exact Or.inl h
      · exact Or.inr (fAt h)
    have gAf : (A.filter (fun y => c y = false)).card = 0 ∨ (Bs.filter (fun y => c y = true)).card ≤ d := by
      rcases Nat.eq_zero_or_pos (A.filter (fun y => c y = false)).card with h | h
      · exact Or.inl h
      · exact Or.inr (fAf h)
    have gBt : (Bs.filter (fun y => c y = true)).card = 0 ∨ (A.filter (fun y => c y = false)).card ≤ d := by
      rcases Nat.eq_zero_or_pos (Bs.filter (fun y => c y = true)).card with h | h
      · exact Or.inl h
      · exact Or.inr (fBt h)
    have gBf : (Bs.filter (fun y => c y = false)).card = 0 ∨ (A.filter (fun y => c y = true)).card ≤ d := by
      rcases Nat.eq_zero_or_pos (Bs.filter (fun y => c y = false)).card with h | h
      · exact Or.inl h
      · exact Or.inr (fBf h)
    clear fAt fAf fBt fBf fA fB
    have pres : ∀ u ∈ A ∪ Bs, ∀ t : Bool, c u = t →
        0 < (A.filter (fun y => c y = t)).card + (Bs.filter (fun y => c y = t)).card := by
      intro u hu t ht
      rcases Finset.mem_union.mp hu with h | h
      · have := OMA.arx250108735_pos c A u h; rw [ht] at this; omega
      · have := OMA.arx250108735_pos c Bs u h; rw [ht] at this; omega
    have pv := pres v hv (c v) rfl
    have pw := pres w hw (c w) rfl
    have hm1 := le_min_iff.mp hmin
    have hm2 := le_max_iff.mp hmax
    cases hcv : c v <;> cases hcw : c w <;> simp only [hcv, hcw] at pv pw hvw <;>
      first | exact hvw trivial | exact hvw rfl | omega
