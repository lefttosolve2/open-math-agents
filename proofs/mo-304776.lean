import OMAStatements.S_mo_304776
import Mathlib

/-- Walks of length `n` from `i` to `j`. -/
def OMA.mo304776_W {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (n : ℕ) (i j : V) : Finset (Fin (n + 1) → V) :=
  Finset.univ.filter (fun w => w 0 = i ∧ w (Fin.last n) = j ∧
    ∀ t : Fin n, adj (w t.castSucc) (w t.succ))

theorem OMA.mo304776_zero {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (i j : V) :
    (OMA.mo304776_W adj 0 i j).card = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨fun _ => i, ?_⟩
    ext w
    simp only [OMA.mo304776_W, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, _, _⟩
      funext t
      fin_cases t
      exact h1
    · rintro rfl
      exact ⟨rfl, rfl, fun t => t.elim0⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [OMA.mo304776_W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    apply h
    rw [← hw.1, ← hw.2.1]
    rfl

theorem OMA.mo304776_fiber {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (n : ℕ) (i j k : V) :
    ((OMA.mo304776_W adj (n + 1) i j).filter (fun w => w (Fin.last n).castSucc = k)).card =
      (OMA.mo304776_W adj n i k).card * (if adj k j then 1 else 0) := by
  by_cases hkj : adj k j
  · rw [if_pos hkj, mul_one]
    have memW : ∀ (m : ℕ) (a b : V) (w : Fin (m + 1) → V), w ∈ OMA.mo304776_W adj m a b ↔
        (w 0 = a ∧ w (Fin.last m) = b ∧ ∀ t : Fin m, adj (w t.castSucc) (w t.succ)) := by
      intro m a b w
      simp only [OMA.mo304776_W, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Finset.card_bij' (fun w _ => Fin.init w) (fun v _ => Fin.snoc v j) ?hi ?hj ?left_inv ?right_inv
    case hi =>
      intro w hw
      rw [Finset.mem_filter, memW] at hw
      obtain ⟨⟨h0, hl, ha⟩, hk⟩ := hw
      rw [memW]
      refine ⟨h0, hk, fun t => ?_⟩
      have := ha t.castSucc
      simp only [Fin.init]
      rw [← Fin.succ_castSucc]
      exact this
    case hj =>
      intro v hv
      rw [memW] at hv
      obtain ⟨h0, hl, ha⟩ := hv
      rw [Finset.mem_filter, memW]
      refine ⟨⟨?_, Fin.snoc_last _ _, fun t => ?_⟩, ?_⟩
      · rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact h0
      · refine Fin.lastCases ?_ (fun s => ?_) t
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hl]
          exact hkj
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact ha s
      · rw [Fin.snoc_castSucc]
        exact hl
    case left_inv =>
      intro w hw
      rw [Finset.mem_filter, memW] at hw
      rw [← hw.1.2.1]
      exact Fin.snoc_init_self w
    case right_inv =>
      intro v _
      funext t
      simp only [Fin.init, Fin.snoc_castSucc]
  · rw [if_neg hkj, mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw1, hk⟩ := hw
    simp only [OMA.mo304776_W, Finset.mem_filter, Finset.mem_univ, true_and] at hw1
    obtain ⟨_, hl, ha⟩ := hw1
    have := ha (Fin.last n)
    rw [hk, Fin.succ_last, hl] at this
    exact hkj this

theorem OMA.mo304776_walks {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (n : ℕ) :
    ∀ i j : V, (OMA.S_mo_304776.adjMat adj ^ n) i j = (OMA.mo304776_W adj n i j).card := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply, OMA.mo304776_zero]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 2) → V => w (Fin.last n).castSucc)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih, OMA.mo304776_fiber]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  unfold Matrix.trace
  simp only [Matrix.diag, OMA.mo304776_walks]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 1) → V => w 0)
    (s := OMA.S_mo_304776.closedWalks adj n) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext w
  simp only [OMA.mo304776_W, OMA.S_mo_304776.closedWalks, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨h0, hl, ha⟩
    exact ⟨⟨h0.trans hl.symm, ha⟩, h0⟩
  · rintro ⟨⟨h0, ha⟩, hi⟩
    exact ⟨hi, h0.symm.trans hi, ha⟩
