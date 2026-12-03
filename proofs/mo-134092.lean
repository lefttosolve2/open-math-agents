import OMAStatements.S_mo_134092

open OMA.S_mo_134092

private theorem flipZero (x : Bool) : bit (flip false x) = bit x := by
  cases x <;> rfl

private theorem flipOne (x : Bool) : bit (flip true x) = 1 - bit x := by
  cases x <;> norm_num [bit, OMA.S_mo_134092.flip]

private theorem rowEquiv {r : ℕ} (b y : Bool) (a : Fin r → Bool) (c : Fin r → ℝ) :
    (bit y = bit b + ∑ j, c j * (bit (a j) - bit b)) ↔
      bit (flip b y) = ∑ j, c j * bit (flip b (a j)) := by
  cases b
  · rw [show bit false = (0 : ℝ) by rfl]
    simp only [zero_add, sub_zero, flipZero]
  · have hterm (j : Fin r) :
        c j * (bit (a j) - bit true) = -(c j * bit (flip true (a j))) := by
      rw [flipOne, show bit true = (1 : ℝ) by rfl]
      ring
    simp only [hterm, Finset.sum_neg_distrib, flipOne]
    rw [show bit true = (1 : ℝ) by rfl]
    constructor <;> intro h <;> linarith

/-- A bit flip aligns each base coordinate with zero, so repeated profiles share one equation. -/
theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  classical
  intro D r b a y
  have hrow (i : Fin D) (c : Fin r → ℝ) :
      (bit (y i) = bit (b i) + ∑ j, c j * (bit (a j i) - bit (b i))) ↔
        bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) :=
    rowEquiv (b i) (y i) (fun j => a j i) c
  constructor
  · rintro ⟨c, hc⟩
    have hflip (i : Fin D) := (hrow i c).mp (hc i)
    let t (p : Fin r → Bool) : Bool := if (∑ j, c j * bit (p j)) = 1 then true else false
    have ht (i : Fin D) : t (profile b a i) = flip (b i) (y i) := by
      dsimp [t]
      rw [← hflip i]
      cases he : flip (b i) (y i) <;> norm_num [bit, he]
    refine ⟨t, c, ht, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [ht]
    exact hflip i
  · rintro ⟨t, c, ht, hc⟩
    refine ⟨c, fun i => (hrow i c).mpr ?_⟩
    rw [← ht i]
    exact hc (profile b a i) ⟨i, rfl⟩
