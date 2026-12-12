import OMAStatements.S_mo_420705
import Mathlib

/-!
Part 1: everything follows from bilinearity, symmetry and positivity of the inner
products, the adjunction `⟨d x, y⟩ = ⟨x, d† y⟩` and `d ∘ d = 0`. In particular `d 0 = 0`,
`d† 0 = 0` and `d† ∘ d† = 0` are obtained from positivity (`⟨v, v⟩ = 0 → v = 0`).
Part 2: direct computations on `Fin 3 → ℤ`.
-/

open OMA.S_mo_420705 in
theorem OMA.solution : type_of% @OMA.S_mo_420705.main := by
  have izl : ∀ (V : IntInnerSpace) (w : V.Vec), V.inner V.zero w = 0 := by
    intro V w
    have h := V.inner_add_left V.zero V.zero w
    rw [V.zero_add] at h
    omega
  have izr : ∀ (V : IntInnerSpace) (w : V.Vec), V.inner w V.zero = 0 := by
    intro V w
    rw [V.inner_symm]
    exact izl V w
  have iar : ∀ (V : IntInnerSpace) (u v w : V.Vec),
      V.inner u (V.add v w) = V.inner u v + V.inner u w := by
    intro V u v w
    rw [V.inner_symm u (V.add v w), V.inner_add_left, V.inner_symm v u, V.inner_symm w u]
  refine ⟨?_, ?_⟩
  · intro C n
    have adj' : ∀ (k : Nat) (y : (C.Omega (k+1)).Vec) (x : (C.Omega k).Vec),
        (C.Omega k).inner (C.dAdj k y) x = (C.Omega (k+1)).inner y (C.d k x) := by
      intro k y x
      rw [(C.Omega k).inner_symm (C.dAdj k y) x, ← C.adj, (C.Omega (k+1)).inner_symm]
    have d0 : ∀ k, C.d k (C.Omega k).zero = (C.Omega (k+1)).zero := by
      intro k
      apply ((C.Omega (k+1)).inner_eq_zero_iff _).mp
      rw [C.adj]
      exact izl _ _
    have dA0 : ∀ k, C.dAdj k (C.Omega (k+1)).zero = (C.Omega k).zero := by
      intro k
      apply ((C.Omega k).inner_eq_zero_iff _).mp
      rw [adj']
      exact izl _ _
    have dAz : ∀ k (v : (C.Omega (k+1)).Vec), v = (C.Omega (k+1)).zero →
        C.dAdj k v = (C.Omega k).zero := by
      intro k v hv
      rw [hv]
      exact dA0 k
    have dAdA : ∀ k (z : (C.Omega (k+1+1)).Vec),
        C.dAdj k (C.dAdj (k+1) z) = (C.Omega k).zero := by
      intro k z
      apply ((C.Omega k).inner_eq_zero_iff _).mp
      rw [adj', adj', C.d_comp_d]
      exact izr _ _
    have E : ∀ x : (C.Omega (n+1)).Vec,
        (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := by
      intro x
      have e1 : (C.Omega (n+2)).inner (C.d (n+1) x) (C.d (n+1) x) =
          (C.Omega (n+1)).inner x (C.dAdj (n+1) (C.d (n+1) x)) := C.adj (n+1) x (C.d (n+1) x)
      have e2 : (C.Omega (n+1)).inner (C.d n (C.dAdj n x)) x =
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := C.adj n (C.dAdj n x) x
      have s := (C.Omega (n+1)).inner_symm x (C.d n (C.dAdj n x))
      show (C.Omega (n+1)).inner x
        ((C.Omega (n+1)).add (C.dAdj (n+1) (C.d (n+1) x)) (C.d n (C.dAdj n x))) = _
      rw [iar]
      linarith
    have Z : ∀ x : (C.Omega (n+1)).Vec, hodgeLap C (n+1) x = (C.Omega (n+1)).zero →
        C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero := by
      intro x hx
      have h0 := E x
      rw [hx, izr] at h0
      have a := (C.Omega (n+2)).inner_nonneg (C.d (n+1) x)
      have b := (C.Omega n).inner_nonneg (C.dAdj n x)
      exact ⟨((C.Omega (n+2)).inner_eq_zero_iff _).mp (by linarith),
        ((C.Omega n).inner_eq_zero_iff _).mp (by linarith)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases n with _ | m
      · intro x y
        show (C.Omega 0).inner (C.dAdj 0 (C.d 0 x)) y = (C.Omega 0).inner x (C.dAdj 0 (C.d 0 y))
        rw [adj', ← C.adj]
      · intro x y
        have e1 : (C.Omega (m+1)).inner (C.dAdj (m+1) (C.d (m+1) x)) y =
            (C.Omega (m+1+1)).inner (C.d (m+1) x) (C.d (m+1) y) := adj' _ _ _
        have e2 : (C.Omega (m+1)).inner (C.d m (C.dAdj m x)) y =
            (C.Omega m).inner (C.dAdj m x) (C.dAdj m y) := C.adj _ _ _
        have e3 : (C.Omega (m+1)).inner x (C.dAdj (m+1) (C.d (m+1) y)) =
            (C.Omega (m+1+1)).inner (C.d (m+1) x) (C.d (m+1) y) := (C.adj _ _ _).symm
        have e4 : (C.Omega (m+1)).inner x (C.d m (C.dAdj m y)) =
            (C.Omega m).inner (C.dAdj m x) (C.dAdj m y) := by
          rw [(C.Omega (m+1)).inner_symm, C.adj, (C.Omega m).inner_symm]
        show (C.Omega (m+1)).inner
            ((C.Omega (m+1)).add (C.dAdj (m+1) (C.d (m+1) x)) (C.d m (C.dAdj m x))) y =
          (C.Omega (m+1)).inner x
            ((C.Omega (m+1)).add (C.dAdj (m+1) (C.d (m+1) y)) (C.d m (C.dAdj m y)))
        rw [(C.Omega (m+1)).inner_add_left, iar, e1, e2, e3, e4]
    · intro x
      have e : (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) :=
        (C.adj 0 x (C.d 0 x)).symm
      refine ⟨e, ?_, ?_⟩
      · rw [e]
        exact (C.Omega 1).inner_nonneg _
      · constructor
        · intro h
          apply ((C.Omega 1).inner_eq_zero_iff _).mp
          rw [← e, h, izr]
        · intro h
          exact dAz 0 _ h
    · intro x
      refine ⟨E x, ?_, ?_⟩
      · rw [E x]
        exact add_nonneg ((C.Omega (n+2)).inner_nonneg _) ((C.Omega n).inner_nonneg _)
      · constructor
        · exact Z x
        · rintro ⟨h1, h2⟩
          show (C.Omega (n+1)).add (C.dAdj (n+1) (C.d (n+1) x)) (C.d n (C.dAdj n x)) = _
          rw [dAz (n+1) _ h1, h2, d0, (C.Omega (n+1)).zero_add]
    · intro a b h hh
      obtain ⟨hd, hdA⟩ := Z h hh
      refine ⟨?_, ?_, ?_⟩
      · rw [← C.adj, C.d_comp_d]
        exact izl _ _
      · rw [C.adj, hdA, izr]
      · rw [(C.Omega (n+1)).inner_symm, ← C.adj, hd]
        exact izl _ _
    · rcases n with _ | m
      · intro x
        have h2 : C.dAdj (0+1) (C.d (0+1) (C.d 0 x)) = (C.Omega (0+1)).zero :=
          dAz _ _ (C.d_comp_d 0 x)
        show C.d 0 (C.dAdj 0 (C.d 0 x)) = (C.Omega (0+1)).add
          (C.dAdj (0+1) (C.d (0+1) (C.d 0 x))) (C.d 0 (C.dAdj 0 (C.d 0 x)))
        rw [h2, (C.Omega (0+1)).zero_add]
      · intro x
        have h1 : C.d (m+1) (C.d m (C.dAdj m x)) = (C.Omega (m+1+1)).zero := C.d_comp_d m _
        have h2 : C.dAdj (m+1+1) (C.d (m+1+1) (C.d (m+1) x)) = (C.Omega (m+1+1)).zero :=
          dAz _ _ (C.d_comp_d (m+1) x)
        show C.d (m+1) ((C.Omega (m+1)).add (C.dAdj (m+1) (C.d (m+1) x)) (C.d m (C.dAdj m x))) =
          (C.Omega (m+1+1)).add (C.dAdj (m+1+1) (C.d (m+1+1) (C.d (m+1) x)))
            (C.d (m+1) (C.dAdj (m+1) (C.d (m+1) x)))
        rw [C.d_add, h1, h2, (C.Omega (m+1+1)).add_zero, (C.Omega (m+1+1)).zero_add]
    · rcases n with _ | m
      · intro y
        have hz : C.dAdj 0 (C.dAdj (0+1) (C.d (0+1) y)) = (C.Omega 0).zero := dAdA 0 _
        show C.dAdj 0 ((C.Omega (0+1)).add (C.dAdj (0+1) (C.d (0+1) y)) (C.d 0 (C.dAdj 0 y))) =
          C.dAdj 0 (C.d 0 (C.dAdj 0 y))
        rw [C.dAdj_add, hz, (C.Omega 0).zero_add]
      · intro y
        have hz : C.dAdj (m+1) (C.dAdj (m+1+1) (C.d (m+1+1) y)) = (C.Omega (m+1)).zero :=
          dAdA (m+1) _
        have hz2 : C.d m (C.dAdj m (C.dAdj (m+1) y)) = (C.Omega (m+1)).zero := by
          rw [dAdA m y, d0 m]
        show C.dAdj (m+1) ((C.Omega (m+1+1)).add (C.dAdj (m+1+1) (C.d (m+1+1) y))
            (C.d (m+1) (C.dAdj (m+1) y))) =
          (C.Omega (m+1)).add (C.dAdj (m+1) (C.d (m+1) (C.dAdj (m+1) y)))
            (C.d m (C.dAdj m (C.dAdj (m+1) y)))
        rw [C.dAdj_add, hz, hz2, (C.Omega (m+1)).zero_add, (C.Omega (m+1)).add_zero]
  · have H3 : ∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e := by
      intro α e
      fin_cases e
      · show (α 0 + α 1 + α 2) + ((α 0 - α 1) - (α 2 - α 0)) = 3 * α 0
        ring
      · show (α 0 + α 1 + α 2) + ((α 1 - α 2) - (α 0 - α 1)) = 3 * α 1
        ring
      · show (α 0 + α 1 + α 2) + ((α 2 - α 0) - (α 1 - α 2)) = 3 * α 2
        ring
    refine ⟨?_, ?_, ?_, ?_, ?_, H3, ?_, ?_⟩
    · intro f
      show (f 1 - f 0) + (f 2 - f 1) + (f 0 - f 2) = 0
      ring
    · intro f α
      show (f 1 - f 0) * α 0 + (f 2 - f 1) * α 1 + (f 0 - f 2) * α 2 =
        f 0 * (α 2 - α 0) + f 1 * (α 0 - α 1) + f 2 * (α 1 - α 2)
      ring
    · intro α c
      show (α 0 + α 1 + α 2) * c = α 0 * c + α 1 * c + α 2 * c
      ring
    · intro f
      refine ⟨?_, ?_, ?_⟩
      · show (f 0 - f 2) - (f 1 - f 0) = (f 0 - f 1) + (f 0 - f 2)
        ring
      · show (f 1 - f 0) - (f 2 - f 1) = (f 1 - f 0) + (f 1 - f 2)
        ring
      · show (f 2 - f 1) - (f 0 - f 2) = (f 2 - f 0) + (f 2 - f 1)
        ring
    · intro α
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
      · show α 0 + α 1 + α 2 = α 0 - (-α 2 - α 1)
        ring
      · show α 0 + α 1 + α 2 = α 1 - (-α 0 - α 2)
        ring
      · show α 0 + α 1 + α 2 = α 2 - (-α 1 - α 0)
        ring
    · intro α
      constructor
      · intro h
        funext e
        have h' : triLap1 α e = 0 := congrFun h e
        rw [H3] at h'
        show α e = 0
        omega
      · intro h
        funext e
        simp [H3, h]
    · refine ⟨fun _ => 1, fun h => ?_, ?_⟩
      · have h0 : (1 : Int) = 0 := congrFun h 0
        exact one_ne_zero h0
      · funext e
        fin_cases e <;> rfl
