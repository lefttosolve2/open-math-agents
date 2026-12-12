import OMAStatements.S_mo_146927
open Set OMA.S_mo_146927

theorem OMA.solution : type_of% @OMA.S_mo_146927.main := by
  intro E ι _ _ _ L D J id0 law commute lap potential riesz
  have left (s : ℝ) (x : E) : J (-s) (J s x) = x := by
    rw [← law, neg_add_cancel, id0]
  have right (s : ℝ) (x : E) : J s (J (-s) x) = x := by
    rw [← law, add_neg_cancel, id0]
  have forget (s : ℝ) (hs : 0 ≤ s) (x : E) (hx : J s x ∈ L) : x ∈ L := by
    simpa only [left] using potential s hs _ hx
  have first (x : E) : J 1 x ∈ L ↔ x ∈ L ∧ ∀ i, D i x ∈ L := by
    constructor
    · intro hx
      refine ⟨forget 1 (by norm_num) x hx, fun i => ?_⟩
      simpa only [commute, left] using riesz i _ hx
    · rintro ⟨hx, hd⟩
      have e : J 1 x = J (-1) x - ∑ i, J (-1) (D i (D i x)) := by
        calc
          _ = J (-1) (J 2 x) := by rw [← law]; norm_num
          _ = _ := by rw [lap, map_sub, map_sum]
      rw [e]
      exact L.sub_mem (potential 1 (by norm_num) _ hx) (L.sum_mem (fun i _ => riesz i _ (hd i)))
  constructor
  · intro s hs
    have image (y : E) (hy : y ∈ L) : J (-s) y ∈ L ∧ J s (J (-s) y) ∈ L :=
      ⟨potential s hs.le y hy, by rwa [right]⟩
    refine ⟨?_, ⟨fun _ h => h.2, ?_, ?_⟩, ⟨fun x _ => left s x, fun y _ => right s y⟩⟩
    · ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact image y hy, fun h => ⟨J s x, h.2, left s x⟩⟩
    · intro x _ y _ h
      simpa only [left] using congrArg (J (-s)) h
    · intro y hy
      exact ⟨J (-s) y, image y hy, right s y⟩
  · have all (k : ℕ) (x : E) : Weak L D k x ↔ J k x ∈ L := by
      induction k generalizing x with
      | zero => simp [Weak, id0]
      | succ k ih =>
        rw [Weak, Nat.cast_succ, add_comm, law, first]
        simp only [ih, commute]
        constructor
        · rintro ⟨hx, hd⟩
          have lower (j : ℕ) (hj : j ≤ k) (i : ι) : J j (D i x) ∈ L := by
            have h := potential ((k:ℝ) - j) (sub_nonneg.mpr (by exact_mod_cast hj)) _ (hd i)
            rw [← law, show -((k:ℝ) - j) + k = j by ring] at h
            exact h
          have step (j : ℕ) (hj : j ≤ k) : J j x ∈ L := by
            induction j with
            | zero => simpa [id0] using hx
            | succ j ihj =>
              rw [Nat.cast_succ, add_comm, law, first]
              have h := Nat.le_of_succ_le hj
              exact ⟨ihj h, fun i => by rw [commute]; exact lower j h i⟩
          exact ⟨step k le_rfl, hd⟩
        · exact fun h => ⟨forget k (by positivity) x h.1, h.2⟩
    exact fun k x => (all k x).trans ⟨fun h => ⟨forget k (by positivity) x h, h⟩, And.right⟩
