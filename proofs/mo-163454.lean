import OMAStatements.S_mo_163454
import Mathlib

/-!
All parts are elementary: explicit 2 x 2 integer matrix computations, identities in an abelian
group (after rewriting the recursive `natSmul` as the usual `n • x`), finite checks over
`Fin 12`, `Fin 4 × Fin 6`, and Euclidean division in the integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  have hn : ∀ (A : Type) [AddCommGroup A] (n : ℕ) (x : A),
      OMA.S_mo_163454.natSmul n x = n • x := by
    intro A _ n x
    induction n with
    | zero =>
      show (0 : A) = 0 • x
      rw [zero_nsmul]
    | succ k ih =>
      show OMA.S_mo_163454.natSmul k x + x = (k + 1) • x
      rw [ih, succ_nsmul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact fun h => absurd (congrArg OMA.S_mo_163454.Mat2Z.a h) (by decide)
    · exact fun h => absurd (congrArg OMA.S_mo_163454.Mat2Z.a h) (by decide)
    · exact fun h => absurd (congrArg OMA.S_mo_163454.Mat2Z.a h) (by decide)
  · intro A _
    constructor
    · rintro s u ⟨h1, h2, h3⟩
      simp only [hn] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩
      · have e : 12 • (u - s) = 2 • (6 • u) - 3 • (4 • s) := by abel
        rw [e, h1, h2, smul_zero, smul_zero, sub_zero]
      · calc s = -(3 • (u - s)) + (3 • u - 2 • s) := by abel
          _ = -(3 • (u - s)) := by rw [← h3]; abel
      · calc u = -(2 • (u - s)) + (3 • u - 2 • s) := by abel
          _ = -(2 • (u - s)) := by rw [← h3]; abel
    · intro g hg
      simp only [OMA.S_mo_163454.IsSL2AbHom, hn] at hg ⊢
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · have e : (4 : ℕ) • (-((3 : ℕ) • g) : A) = (-((12 : ℕ) • g) : A) := by abel
        rw [e, hg, neg_zero]
      · have e : (6 : ℕ) • (-((2 : ℕ) • g) : A) = (-((12 : ℕ) • g) : A) := by abel
        rw [e, hg, neg_zero]
      · abel
      · abel
  · rintro s u ⟨h1, h2, h3⟩
    constructor <;> omega
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro k₁ k₂
    dsimp only [OMA.S_mo_163454.z12ToProd]
    omega
  · intro A _ t
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [hn] at h ⊢
      have e : 30 • t = 3 • (10 • t) := by abel
      rw [e, h, smul_zero]
  · intro m hm
    have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    constructor
    · intro x hx
      rcases mul_eq_zero.mp hx with h | h
      · omega
      · exact h
    · intro x
      have hlt := Int.emod_lt_of_pos x hm0
      have hnn := Int.emod_nonneg x hm0.ne'
      refine ⟨⟨(x % (m : ℤ)).toNat, by omega⟩, ⟨x / (m : ℤ), ?_⟩, ?_⟩
      · have h := Int.mul_ediv_add_emod x (m : ℤ)
        show x = (m : ℤ) * (x / (m : ℤ)) + (((x % (m : ℤ)).toNat : ℕ) : ℤ)
        omega
      · rintro r' ⟨q', hq'⟩
        have hr' : ((r'.val : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast r'.isLt
        have h1 : x % (m : ℤ) = (r'.val : ℤ) := by
          rw [hq', Int.add_comm, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) hr'
        apply Fin.ext
        show r'.val = (x % (m : ℤ)).toNat
        omega
