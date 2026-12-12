import OMAStatements.S_mo_278816
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Crux. For every type K with a commutative ring structure, assume
  (∀ x : K, (2 : K) * x = 0 → x = 0) and
  (∀ x : K, (3 : K) * x = 0 → x = 0).
Let Gr = K × (K × K) × K, with componentwise addition, subtraction,
and scalar multiplication. Define
  H (x, (y, z), w) = (x, (0, 0), -w),
  F (x, (y, z), w) = (0, (0, 0), x), and
  E (x, (y, z), w) = (w, (0, 0), 0).
For every E' : Gr → Gr, if
  (∀ u v : Gr, E' (u + v) = E' u + E' v) and
  (∀ (c : K) (v : Gr), E' (c • v) = c • E' v) and
  (∀ v : Gr, H (E' v) - E' (H v) = (2 : K) • E' v) and
  (∀ v : Gr, E' (F v) - F (E' v) = H v),
then ∀ v : Gr, E' v = E v.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ noZeroDivisors
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro h
        rcases noZeroDivisors x y h with hx | hy
        · exact Or.inr hx
        · exact Or.inl hy
      · rintro (rfl | rfl)
        · exact mul_zero x
        · exact zero_mul y
    · intro x y
      constructor
      · rintro ⟨rfl, rfl⟩
        rfl
      · intro h
        exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · intro t tInv ht
      refine ⟨fun p => (p.1, p.2 * tInv), fun q => (q.1, q.2 * t), ?_, ?_, ?_, ?_⟩
      · intro p hp
        change p.1 * (p.2 * tInv) = 1
        rw [← mul_assoc, hp, ht]
      · intro q hq
        change q.1 * (q.2 * t) = t
        rw [← mul_assoc, hq, one_mul]
      · intro p _
        refine Prod.ext ?_ ?_
        · rfl
        change p.2 * tInv * t = p.2
        rw [mul_assoc, mul_comm tInv t, ht, mul_one]
      · intro q _
        refine Prod.ext ?_ ?_
        · rfl
        change q.2 * t * tInv = q.2
        rw [mul_assoc, ht, mul_one]
  · intro K _
    dsimp only
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_,
      ?_, ?_, ?_, fun _ => rfl, fun _ => rfl,
      ?_, ?_, fun _ h => ⟨h, h⟩, fun _ => rfl, fun _ => rfl⟩
    · intro h he
      exact h (congrArg Prod.snd he)
    · rintro ⟨x, y⟩
      simp
    · intro a
      simp
    · intro b
      simp
    · rintro ⟨x, y⟩
      constructor
      · rintro ⟨q, hq⟩
        exact (congrArg Prod.fst hq).symm
      · intro hx
        exact ⟨(y, 0), Prod.ext hx.symm rfl⟩
    · intro p
      simp
  · intro R V _ _ _ N Wm1 W0 _ hImage hKernel hDiff hSurj
    refine ⟨fun w => ⟨hSurj w, ?_⟩, fun v => ⟨hKernel v, ?_⟩⟩
    · rintro ⟨v, rfl⟩
      exact hImage v
    · intro hv
      have he : N v = N 0 := hv.trans (map_zero N).symm
      simpa using hDiff v 0 he
  · intro K _ h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      simp [Prod.mk.injEq]
      ring
    · intro v
      simp [Prod.mk.injEq]
      ring
    · intro v
      simp
    · rintro ⟨x, ⟨y, z⟩, w⟩
      simp
    · intro E' hAdd hSmul hH hF
      have hZero : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
        simpa using hSmul 0 (0, (0, 0), 0)
      have hFirst (x : K) : E' (x, (0, 0), 0) = (0, (0, 0), 0) := by
        have h := hH (x, (0, 0), 0)
        simp [Prod.mk.injEq] at h
        rcases h with ⟨ha, ⟨hb, hc⟩, hd⟩
        refine Prod.ext (h2 _ ?_) (Prod.ext (Prod.ext (h3 _ ?_) (h3 _ ?_)) (h2 _ (h2 _ ?_)))
        · linear_combination -ha
        · linear_combination -hb
        · linear_combination -hc
        -- Cancel the factor of four by applying h2 twice.
        · linear_combination -hd
      have hMiddle (y z : K) : E' (0, (y, z), 0) = (0, (0, 0), 0) := by
        have h := hH (0, (y, z), 0)
        simp [hZero, Prod.mk.injEq] at h
        rcases h with ⟨ha, ⟨hb, hc⟩, hd⟩
        refine Prod.ext ?_ (Prod.ext (Prod.ext (h2 _ ?_) (h2 _ ?_)) (h3 _ ?_))
        · linear_combination -ha
        · linear_combination -hb
        · linear_combination -hc
        · linear_combination -hd
      have hLast (w : K) : E' (0, (0, 0), w) = (w, (0, 0), 0) := by
        simpa [hFirst] using hF (w, (0, 0), 0)
      rintro ⟨x, ⟨y, z⟩, w⟩
      have hFirstMiddle : E' (x, (y, z), 0) = (0, (0, 0), 0) := by
        simpa [hFirst, hMiddle] using hAdd (x, (0, 0), 0) (0, (y, z), 0)
      simpa [hFirstMiddle, hLast] using hAdd (x, (y, z), 0) (0, (0, 0), w)
