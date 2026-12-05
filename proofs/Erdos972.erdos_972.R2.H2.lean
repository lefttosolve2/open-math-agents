import OMAReductions.R_Erdos972_erdos_972_R2

-- Step Erdos972.erdos_972.R2.H2: hypothesis H2 of reduction Erdos972.erdos_972.R2
-- Credit: @experimental-penguin

-- Given 0 ≤ x and q ≤ x < q+1 with q a natural, the natural floor of x is q.
private lemma floor_of_interval (a : ℝ) (q : ℕ)
    (h0 : 0 ≤ a) (hle : (q : ℝ) ≤ a) (hlt : a < (q : ℝ) + 1) :
    Nat.floor a = q := by
  exact (Nat.floor_eq_iff h0).mpr ⟨hle, hlt⟩

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H2 := by
  intro h α hα1 hαirr
  obtain ⟨S, hSinf, hS⟩ := h α hα1 hαirr
  refine ⟨S, hSinf, ?_⟩
  intro pq hpq
  have ⟨hp1, hp2, hle, hlt⟩ := hS pq hpq
  have h0 : 0 ≤ α * (pq.1 : ℝ) := by
    exact mul_nonneg (le_of_lt (lt_trans zero_lt_one hα1)) (Nat.cast_nonneg pq.1)
  have hfloor : Nat.floor (α * (pq.1 : ℝ)) = pq.2 :=
    floor_of_interval (α * (pq.1 : ℝ)) pq.2 h0 hle hlt
  constructor
  · unfold Erdos972.primeSet
    constructor
    · exact hp1
    · simpa [hfloor] using hp2
  · exact hfloor.symm
