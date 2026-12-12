import OMAStatements.S_mo_163454
import Mathlib

namespace OMA.Sol163454
open OMA.S_mo_163454

theorem ns {A : Type} [AddCommGroup A] (n : Nat) (x : A) : natSmul n x = n • x := by
  induction n with
  | zero => simp [natSmul]
  | succ n ih => simp [natSmul, ih, succ_nsmul]

end OMA.Sol163454

/-- Matrix facts by computation; in an abelian group `4s = 0, 6u = 0, 2s = 3u` is equivalent to
`s = -3g, u = -2g` with `g = u - s`, `12g = 0`; the finite checks are by `decide`; the last part is
Euclidean division in ℤ. -/
theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  open OMA.S_mo_163454 OMA.Sol163454 in
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd (congrArg Mat2Z.a h) (by decide),
    fun h => absurd (congrArg Mat2Z.a h) (by decide), fun h => absurd (congrArg Mat2Z.a h) (by decide)⟩, ?_, ?_, ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro A _
    refine ⟨?_, ?_⟩
    · rintro s u ⟨h4, h6, h23⟩
      simp only [ns] at *
      refine ⟨?_, ?_, ?_⟩
      · have : (12 : ℕ) • (u - s) = 2 • ((6 : ℕ) • u) - 3 • ((4 : ℕ) • s) := by
          rw [smul_sub, smul_smul, smul_smul]; norm_num
        rw [this, h4, h6]; simp
      · have : s = -((3 : ℕ) • (u - s)) + ((3 : ℕ) • u - (2 : ℕ) • s) := by
          rw [smul_sub]; abel
        rw [← h23, sub_self, add_zero] at this
        exact this
      · have : u = -((2 : ℕ) • (u - s)) + ((3 : ℕ) • u - (2 : ℕ) • s) := by
          rw [smul_sub]; abel
        rw [← h23, sub_self, add_zero] at this
        exact this
    · intro g hg
      simp only [ns] at hg
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [ns, smul_neg, smul_smul]; norm_num [hg]
      · simp only [ns, smul_neg, smul_smul]; norm_num [hg]
      · simp only [ns, smul_neg, smul_smul]; norm_num
      · simp only [ns]; abel
  · intro s u ⟨h1, h2, _⟩; omega
  · intro A _ t
    simp only [OMA.Sol163454.ns]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have : (30 : ℕ) • t = 3 • ((10 : ℕ) • t) := by rw [smul_smul]; norm_num
      rw [this, h, smul_zero]
  · intro m hm
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rcases mul_eq_zero.mp hx with h | h
      · omega
      · exact h
    · refine ⟨⟨(x % (m : Int)).toNat, ?_⟩, ⟨x / m, ?_⟩, ?_⟩
      · have := Int.emod_lt_of_pos x (by omega : (0 : Int) < m)
        have := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
        omega
      · have := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
        rw [Int.toNat_of_nonneg this]
        exact (Int.mul_ediv_add_emod x m).symm
      · rintro r' ⟨q, hq⟩
        apply Fin.ext
        have h0 := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
        have hr := r'.isLt
        have : x % (m : Int) = (r'.val : Int) := by
          rw [hq, add_comm, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        simp only
        omega
