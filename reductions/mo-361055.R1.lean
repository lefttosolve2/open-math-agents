import OMAStatements.S_mo_361055

-- Reduction mo-361055.R1 of If $(Y,T)$ is a connected minimal system with a symbolic extension of linear word complexity, is $(Y,T)$ equicontinuous?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_361055_R1

open Set OMA.S_mo_361055

private theorem equicontinuous_of_diagonal {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (S : Y ≃ₜ Y)
    (hdiag : ∀ a b : Y,
      (∀ ε > (0 : ℝ), ∃ c d : Y, dist c a < ε ∧ dist d b < ε ∧
        ∃ n : ℤ, dist ((S.toEquiv ^ n) c) ((S.toEquiv ^ n) d) < ε) → a = b) :
    Equicontinuous (fun n : ℤ => ((S.toEquiv ^ n : Equiv.Perm Y) : Y → Y)) := by
  suffices h : UniformEquicontinuous
      (fun n : ℤ => ((S.toEquiv ^ n : Equiv.Perm Y) : Y → Y)) from h.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  by_contra! h
  obtain ⟨η, hη, hsep⟩ := h
  let A (ε : ℝ) : Set (Y × Y) := {p | η ≤ dist p.1 p.2 ∧
    ∃ n : ℤ, dist ((S.toEquiv ^ n) p.1) ((S.toEquiv ^ n) p.2) < ε}
  let R := {ε : ℝ // 0 < ε}
  have hmono : Monotone A := by
    intro ε δ hεδ p hp
    obtain ⟨hp, n, hn⟩ := hp
    exact ⟨hp, n, hn.trans_le hεδ⟩
  have hnonempty (ε : R) : (A ε.1).Nonempty := by
    obtain ⟨x, y, hxy, n, hn⟩ := hsep ε.1 ε.2
    have hinv (z : Y) : (S.toEquiv ^ (-n)) ((S.toEquiv ^ n) z) = z := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    exact ⟨((S.toEquiv ^ n) x, (S.toEquiv ^ n) y), hn, -n, by
      simpa only [hinv] using hxy⟩
  have hdir : Directed (· ⊇ ·) (fun ε : R => closure (A ε.1)) := by
    intro ε δ
    exact ⟨⟨min ε.1 δ.1, lt_min ε.2 δ.2⟩,
      closure_mono (hmono (min_le_left _ _)), closure_mono (hmono (min_le_right _ _))⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun ε : R => closure (A ε.1)) hdir (fun ε => (hnonempty ε).closure)
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  have hpdist : η ≤ dist p.1 p.2 := by
    have hc : IsClosed {q : Y × Y | η ≤ dist q.1 q.2} :=
      isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    exact closure_minimal (fun _ hq => hq.1) hc
      (mem_iInter.mp hp ⟨1, zero_lt_one⟩)
  have heq : p.1 = p.2 := hdiag p.1 p.2 (by
    intro ε hε
    have hopen : IsOpen (Metric.ball p.1 ε ×ˢ Metric.ball p.2 ε) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hmem : p ∈ Metric.ball p.1 ε ×ˢ Metric.ball p.2 ε :=
      ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
    obtain ⟨q, hq, hA⟩ := mem_closure_iff.mp (mem_iInter.mp hp ⟨ε, hε⟩) _ hopen hmem
    exact ⟨q.1, q.2, hq.1, hq.2, hA.2⟩)
  rw [heq, dist_self] at hpdist
  exact hη.not_ge hpdist

/-- Lift regional proximality along a minimal factor map using finite coordinate windows.
See Auslander, Greschonig and Nagar, Reflections on equicontinuity, after Theorem 13. -/
def H1 : Prop :=
  ∀ (k : ℕ) (X : Set (ℤ → Fin k)) (Y : Type) [MetricSpace Y] [CompactSpace Y]
    (S : Y ≃ₜ Y) (π : X → Y), IsMinimalSubshift k X →
    (∀ y : Y, Dense (range fun n : ℤ => (S.toEquiv ^ n) y)) →
    Continuous π → Function.Surjective π →
    (∀ x : X, ∀ hx : shift k x.1 ∈ X, π ⟨shift k x.1, hx⟩ = S (π x)) →
    ∀ a b : Y,
      (∀ ε > (0 : ℝ), ∃ c d : Y, dist c a < ε ∧ dist d b < ε ∧
        ∃ n : ℤ, dist ((S.toEquiv ^ n) c) ((S.toEquiv ^ n) d) < ε) →
      ∃ x y : X, π x = a ∧ π y = b ∧
        ∀ F : Finset ℤ, ∃ x' y' : X, ∃ n : ℤ,
          (∀ i ∈ F, x'.1 i = x.1 i ∧ y'.1 i = y.1 i) ∧
          (∀ i ∈ F, x'.1 (i + n) = y'.1 (i + n))

/-- The symbolic obstruction: connected factors identify every pair admitting
arbitrarily long matched windows after a simultaneous shift. -/
def H2 : Prop :=
  ∀ (k : ℕ) (X : Set (ℤ → Fin k)) (Y : Type) [MetricSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] (S : Y ≃ₜ Y) (π : X → Y),
    IsMinimalSubshift k X → LinearComplexity k X →
    (∀ y : Y, Dense (range fun n : ℤ => (S.toEquiv ^ n) y)) →
    Continuous π → Function.Surjective π →
    (∀ x : X, ∀ hx : shift k x.1 ∈ X, π ⟨shift k x.1, hx⟩ = S (π x)) →
    ∀ x y : X,
      (∀ F : Finset ℤ, ∃ x' y' : X, ∃ n : ℤ,
        (∀ i ∈ F, x'.1 i = x.1 i ∧ y'.1 i = y.1 i) ∧
        (∀ i ∈ F, x'.1 (i + n) = y'.1 (i + n))) → π x = π y

theorem main : H1 → H2 → type_of% @OMA.S_mo_361055.main := by
  intro hLift hCollapse k X Y _ _ _ S π hX hLin hS hπ hsurj hcomm
  apply equicontinuous_of_diagonal S
  intro a b hprox
  obtain ⟨x, y, hxa, hyb, hxy⟩ := hLift k X Y S π hX hS hπ hsurj hcomm a b hprox
  exact hxa.symm.trans ((hCollapse k X Y S π hX hLin hS hπ hsurj hcomm x y hxy).trans hyb)

end OMA.R_mo_361055_R1
