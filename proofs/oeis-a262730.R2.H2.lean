import OMAReductions.R_oeis_a262730_R2

-- Credit: @para1lel

namespace CubeRank

noncomputable def cut (r : ℕ) := Nat.nth Nat.Prime r

theorem rank_lt {m r : ℕ} : Nat.primeCounting m ≤ r ↔ m < cut r := by
  change Nat.count Nat.Prime (m + 1) ≤ r ↔ m + 1 ≤ Nat.nth Nat.Prime r
  exact Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

theorem rank_eq {m r : ℕ} :
    Nat.primeCounting m = r ↔ (r = 0 ∨ cut (r - 1) ≤ m) ∧ m < cut r := by
  rw [le_antisymm_iff, rank_lt]
  have h := rank_lt (m := m) (r := r - 1)
  omega

end CubeRank


namespace CubeRank

/-- The largest natural number whose cube is at most `n`. -/
def root (n : ℕ) : ℕ := Nat.findGreatest (fun a => a ^ 3 ≤ n) n

theorem cube_le {a n : ℕ} : a ^ 3 ≤ n ↔ a ≤ root n := by
  constructor
  · intro h
    exact Nat.le_findGreatest ((Nat.le_self_pow (by decide : 3 ≠ 0) a).trans h) h
  · intro h
    have hroot : root n ^ 3 ≤ n :=
      Nat.findGreatest_spec (P := fun a => a ^ 3 ≤ n) (Nat.zero_le n)
        (by simp)
    exact (Nat.pow_le_pow_left h 3).trans hroot

@[simp] theorem root_zero : root 0 = 0 := rfl

/-- For `0 < x`, the number of `y ≥ x` with `A ≤ shift + y ^ 3 < B`. -/
def window (x shift A B : ℕ) : ℕ :=
  (root (B - shift - 1) + 1 - x) - (root (A - shift - 1) + 1 - x)

private theorem shift_cube_lt_iff {x shift C y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    shift + y ^ 3 < C ↔ y < root (C - shift - 1) + 1 := by
  by_cases h : shift < C
  · rw [Nat.lt_succ_iff, ← cube_le]
    omega
  · have hz : C - shift - 1 = 0 := by omega
    rw [hz, root_zero]
    omega

private def windowFinset (x shift A B : ℕ) : Finset ℕ :=
  Finset.Ico (max x (root (A - shift - 1) + 1)) (root (B - shift - 1) + 1)

private theorem mem_windowFinset {x shift A B y : ℕ} (hx : 0 < x) :
    y ∈ windowFinset x shift A B ↔ x ≤ y ∧ A ≤ shift + y ^ 3 ∧ shift + y ^ 3 < B := by
  rw [windowFinset, Finset.mem_Ico, max_le_iff]
  constructor
  · rintro ⟨⟨hxy, hlo⟩, hhi⟩
    refine ⟨hxy, ?_, (shift_cube_lt_iff hx hxy).2 hhi⟩
    exact le_of_not_gt fun h => (not_lt_of_ge hlo) ((shift_cube_lt_iff hx hxy).1 h)
  · rintro ⟨hxy, hlo, hhi⟩
    refine ⟨⟨hxy, ?_⟩, (shift_cube_lt_iff hx hxy).1 hhi⟩
    exact le_of_not_gt fun h => (not_lt_of_ge hlo) ((shift_cube_lt_iff hx hxy).2 h)

private theorem card_windowFinset (x shift A B : ℕ) :
    (windowFinset x shift A B).card = window x shift A B := by
  rw [windowFinset, Nat.card_Ico]
  unfold window
  omega

theorem window_pos {x shift A B : ℕ} (hx : 0 < x) :
    0 < window x shift A B ↔ ∃ y : ℕ, x ≤ y ∧ A ≤ shift + y ^ 3 ∧ shift + y ^ 3 < B := by
  rw [← card_windowFinset, Finset.card_pos]
  change (∃ y : ℕ, y ∈ windowFinset x shift A B) ↔ _
  simp only [mem_windowFinset hx]

end CubeRank
namespace CubeRank
open OMA.S_oeis_a262730

noncomputable def low (r : ℕ) : ℕ := if r = 0 then 0 else cut (r-1)

theorem fiber {m r : ℕ} : Nat.primeCounting m = r ↔ low r ≤ m ∧ m < cut r := by
  rw [rank_eq]
  by_cases h : r = 0 <;> simp [low,h]

noncomputable def countT (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 (root ((cut n - 1) / 2)),
    window x (x^3) (low n) (cut n)

private theorem cut_pos (r : ℕ) : 0 < cut r := (Nat.prime_nth_prime r).pos

private theorem sorted_pair {P : ℕ → ℕ → Prop} (hs : ∀ x y, P x y → P y x) :
    (∃ x y, 0 < x ∧ 0 < y ∧ P x y) ↔ ∃ x y, 0 < x ∧ x ≤ y ∧ P x y := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rcases le_total x y with hxy | hyx
    · exact ⟨x,y,hx,hxy,h⟩
    · exact ⟨y,x,hy,hyx,hs x y h⟩
  · rintro ⟨x,y,hx,hxy,h⟩
    exact ⟨x,y,hx,hx.trans_le hxy,h⟩

theorem positiveT (n : ℕ) : 0 < countT n ↔
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = Nat.primeCounting (x^3 + y^3) := by
  rw [sorted_pair (fun x y h => by simpa only [add_comm] using h)]
  unfold countT
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨x,hx,hw⟩
    have hpos := (Finset.mem_Icc.mp hx).1
    obtain ⟨y,hxy,hlo,hhi⟩ := (window_pos hpos).mp hw
    exact ⟨x,y,hpos,hxy,(fiber.mpr ⟨hlo,hhi⟩).symm⟩
  · rintro ⟨x,y,hx,hxy,he⟩
    have hle := Nat.pow_le_pow_left hxy 3
    have hy := fiber.mp he.symm
    exact ⟨x,Finset.mem_Icc.mpr ⟨hx,cube_le.mp (by omega)⟩,
      (window_pos hx).mpr ⟨y,hxy,hy⟩⟩


end CubeRank

theorem OMA.solution : OMA.R_oeis_a262730_R2.H2 := by
  intro p
  change (p.Prime ∧ _) ↔ p.Prime ∧ 0 < CubeRank.countT (p^2)
  rw [CubeRank.positiveT]
