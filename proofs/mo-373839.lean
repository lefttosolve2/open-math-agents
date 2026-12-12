import OMAStatements.S_mo_373839
import Mathlib

/-!
The slicing discriminant formula `Disc = -27 D² N(rev (u × v))²` is a polynomial identity.
`N₂(u) = 0 → u = 0` is the classical 2-adic descent (a, b, c successively even), done by
induction on `|a| + |b| + |c|`.  For `A ∈ GL₃(ℤ)` the cross product of the first two columns
is nonzero since `det A = c3 · (c1 × c2)`.  `GL₂(ℤ)`-invariance follows from
`N(rev (u' × v')) = det³ · N(rev (u × v))`.  The witnesses are column permutations.
-/

open OMA.S_mo_373839 in
theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  have C : ∀ (D : Int) (u v : Vec3), binDisc (sliceForm D u v) =
      -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
    intro D u v
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [binDisc, sliceForm, norm3, rev3, cross3]
    ring
  have desc : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro n
    induction n with
    | zero =>
      intro a b c hn _
      exact ⟨by omega, by omega, by omega⟩
    | succ k ih =>
      intro a b c hn h
      have hEa : Even (a * a * a) := ⟨3 * a * b * c - b ^ 3 - 2 * c ^ 3, by linarith⟩
      have ha : Even a :=
        (Int.even_mul.mp hEa).elim (fun h1 => (Int.even_mul.mp h1).elim id id) id
      obtain ⟨a', rfl⟩ := ha
      have hEb : Even (b * b * b) := ⟨-(2 * a' ^ 3 + c ^ 3 - 3 * a' * b * c), by linarith⟩
      have hb : Even b :=
        (Int.even_mul.mp hEb).elim (fun h1 => (Int.even_mul.mp h1).elim id id) id
      obtain ⟨b', rfl⟩ := hb
      have hEc : Even (c * c * c) :=
        ⟨-(a' ^ 3 + 2 * b' ^ 3 - 3 * a' * b' * c), by linarith⟩
      have hc : Even c :=
        (Int.even_mul.mp hEc).elim (fun h1 => (Int.even_mul.mp h1).elim id id) id
      obtain ⟨c', rfl⟩ := hc
      obtain ⟨h1, h2, h3⟩ := ih a' b' c' (by omega) (by linarith)
      exact ⟨by omega, by omega, by omega⟩
  have N3 : ∀ u : Vec3, norm3 2 u = 0 ↔ u = (0, 0, 0) := by
    intro u
    obtain ⟨a, b, c⟩ := u
    constructor
    · intro h
      simp only [norm3] at h
      obtain ⟨h1, h2, h3⟩ := desc _ a b c le_rfl (by linarith)
      rw [h1, h2, h3]
    · intro h
      rw [h]
      decide
  have d0 : binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) = -108 := by decide
  refine ⟨?_, ?_, ⟨N3, ?_⟩, ?_, ⟨d0, ?_, ?_⟩⟩
  · intro D u v x y
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    constructor
    · simp only [evalCubic, sliceForm, norm3, linComb3]
      ring
    · simp only [norm3, mulRing]
      ring
  · intro D u v _
    exact C D u v
  · intro A hA
    have hm : norm3 2 (rev3 (cross3 A.c1 A.c2)) ≠ 0 := by
      obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨d1, d2, d3⟩⟩ := A
      intro h0
      have hz := (N3 _).mp h0
      simp only [rev3, cross3, Prod.mk.injEq] at hz
      obtain ⟨e3, e2, e1⟩ := hz
      simp only [isGL3Z, det3, cross3] at hA
      have hdet : a1 * (b2 * d3 - b3 * d2) + a2 * (b3 * d1 - b1 * d3) +
          a3 * (b1 * d2 - b2 * d1) = 0 := by
        linear_combination d1 * e1 + d2 * e2 + d3 * e3
      rcases hA with h | h <;> linarith
    exact ⟨hm, by rw [C 2 A.c1 A.c2, d0]; ring⟩
  · intro D p q r s u v hdet
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    show _ → _ → binDisc (sliceForm D (linComb3 p (u1, u2, u3) r (v1, v2, v3))
      (linComb3 q (u1, u2, u3) s (v1, v2, v3))) =
      binDisc (sliceForm D (u1, u2, u3) (v1, v2, v3))
    intro _ _
    have hm : norm3 D (rev3 (cross3 (linComb3 p (u1, u2, u3) r (v1, v2, v3))
        (linComb3 q (u1, u2, u3) s (v1, v2, v3)))) =
        (p * s - q * r) ^ 3 * norm3 D (rev3 (cross3 (u1, u2, u3) (v1, v2, v3))) := by
      simp only [norm3, rev3, cross3, linComb3]
      ring
    rw [C, C, hm]
    rcases hdet with h | h <;> rw [h] <;> ring
  · exact ⟨⟨(1, 0, 0), (0, 0, 1), (0, 1, 0)⟩, Or.inr (by decide), by decide, by decide⟩
  · refine ⟨⟨(0, 1, 0), (0, 0, 1), (1, 0, 0)⟩, Or.inl (by decide), by decide, ?_⟩
    intro x y
    exact ⟨x * x * x + 2 * y * y * y, by simp only [evalCubic, sliceForm, norm3]; ring⟩
