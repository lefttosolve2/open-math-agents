import OMAStatements.S_mo_220812
import Mathlib

/-!
The abelian group `D.M` is turned into an additive commutative group (`setup`), so that the
statements become linear identities checked by `abel`.
Dwork: for `q` with `F q = σ q`, write `q - piL = F c - c` with `c` a unit (surjectivity of
`F - 1` on units); then `l = q - y - σ c + c` is fixed by `F` and `N q = N y + N l`.
The other sign convention, the independence of `y` and of the uniformizer, and the
homomorphism property are obtained in the same way.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220812.main := by
  have setup : ∀ D : OMA.S_mo_220812.DworkExtData, ∃ _ : AddCommGroup D.M.G,
      (∀ a b : D.M.G, D.M.mul a b = a + b) ∧
      (∀ a : D.M.G, D.M.inv a = -a) ∧
      (∀ x y : D.M.G, D.val (x + y) = D.val x + D.val y) ∧
      (∀ x y : D.M.G, D.F (x + y) = D.F x + D.F y) ∧
      (∀ (σ : D.G) (x y : D.M.G), D.act σ (x + y) = D.act σ x + D.act σ y) ∧
      (∀ x y : D.M.G, D.norm (x + y) = D.norm x + D.norm y) ∧
      (∀ u : D.M.G, D.val u = 0 → ∃ c : D.M.G, D.val c = 0 ∧ D.F c + -c = u) ∧
      (∀ a b : D.M.G, OMA.S_mo_220812.ModNorm D a b ↔
        ∃ l : D.M.G, D.F l = l ∧ a = b + D.norm l) ∧
      (∀ (σ : D.G) (p y : D.M.G), OMA.S_mo_220812.IsDworkUnit D σ p y ↔
        (D.val y = 0 ∧ D.F y + -y = D.act σ p + -p)) := by
    intro D
    exact ⟨{ add := D.M.mul
             zero := D.M.one
             neg := D.M.inv
             add_assoc := D.M.mul_assoc
             zero_add := D.M.one_mul
             add_zero := fun a => (D.M.mul_comm a D.M.one).trans (D.M.one_mul a)
             neg_add_cancel := fun a => (D.M.mul_comm (D.M.inv a) a).trans (D.M.mul_inv a)
             add_comm := D.M.mul_comm
             sub := fun a b => D.M.mul a (D.M.inv b)
             sub_eq_add_neg := fun _ _ => rfl
             nsmul := @nsmulRec _ ⟨D.M.one⟩ ⟨D.M.mul⟩
             nsmul_zero := fun _ => rfl
             nsmul_succ := fun _ _ => rfl
             zsmul := @zsmulRec _ ⟨D.M.one⟩ ⟨D.M.mul⟩ ⟨D.M.inv⟩ (@nsmulRec _ ⟨D.M.one⟩ ⟨D.M.mul⟩)
             zsmul_zero' := fun _ => rfl
             zsmul_succ' := fun _ _ => rfl
             zsmul_neg' := fun _ _ => rfl },
      fun _ _ => rfl, fun _ => rfl, D.val_mul, D.F_mul, D.act_mul, D.norm_mul,
      D.frob_unit_surj, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D σ piL y _ hvp hdw
    obtain ⟨_, _, hinv, vadd, Fadd, aadd, nadd, surj, hMod, hDw⟩ := setup D
    have Fneg : ∀ x : D.M.G, D.F (-x) = -D.F x := fun x =>
      map_neg (AddMonoidHom.mk' D.F Fadd) x
    have aneg : ∀ (τ : D.G) (x : D.M.G), D.act τ (-x) = -D.act τ x := fun τ x =>
      map_neg (AddMonoidHom.mk' (D.act τ) (aadd τ)) x
    have nneg : ∀ x : D.M.G, D.norm (-x) = -D.norm x := fun x =>
      map_neg (AddMonoidHom.mk' D.norm nadd) x
    have vneg : ∀ x : D.M.G, D.val (-x) = -D.val x := fun x =>
      map_neg (AddMonoidHom.mk' D.val vadd) x
    obtain ⟨_, hy⟩ := (hDw σ piL y).mp hdw
    refine ⟨?_, ?_⟩
    · intro q hvq hq
      have hw : D.val (q + -piL) = 0 := by
        have h1 := vadd q (-piL)
        have h2 := vneg piL
        omega
      obtain ⟨c, _, hc⟩ := surj _ hw
      have hc' : D.act σ (D.F c) + -(D.act σ c) = D.act σ q + -(D.act σ piL) := by
        have h := congrArg (D.act σ) hc
        simpa only [aadd, aneg] using h
      refine (hMod _ _).mpr ⟨q + -y + -(D.act σ c) + c, ?_, ?_⟩
      · simp only [Fadd, Fneg, D.act_comm_F]
        linear_combination (norm := abel) hq - hy - hc' + hc
      · simp only [nadd, nneg, D.norm_act]
        abel
    · intro q hvq hq
      have hw : D.val (D.F q + -piL) = 0 := by
        have h1 := vadd (D.F q) (-piL)
        have h2 := vneg piL
        have h3 := D.F_val q
        omega
      obtain ⟨c, _, hc⟩ := surj _ hw
      have hc' : D.act σ (D.F c) + -(D.act σ c) = D.act σ (D.F q) + -(D.act σ piL) := by
        have h := congrArg (D.act σ) hc
        simpa only [aadd, aneg] using h
      refine (hMod _ _).mpr ⟨q + y + D.act σ c + -c, ?_, ?_⟩
      · simp only [Fadd, Fneg, D.act_comm_F]
        linear_combination (norm := abel) hy - hc + hc' + hq
      · rw [hinv]
        simp only [nadd, nneg, D.norm_act]
        abel
  · intro D σ piL y1 _ hvp hdw
    obtain ⟨_, _, _, vadd, Fadd, aadd, nadd, surj, hMod, hDw⟩ := setup D
    have Fneg : ∀ x : D.M.G, D.F (-x) = -D.F x := fun x =>
      map_neg (AddMonoidHom.mk' D.F Fadd) x
    have aneg : ∀ (τ : D.G) (x : D.M.G), D.act τ (-x) = -D.act τ x := fun τ x =>
      map_neg (AddMonoidHom.mk' (D.act τ) (aadd τ)) x
    have nneg : ∀ x : D.M.G, D.norm (-x) = -D.norm x := fun x =>
      map_neg (AddMonoidHom.mk' D.norm nadd) x
    have vneg : ∀ x : D.M.G, D.val (-x) = -D.val x := fun x =>
      map_neg (AddMonoidHom.mk' D.val vadd) x
    obtain ⟨hy0, hy⟩ := (hDw σ piL y1).mp hdw
    refine ⟨?_, ?_, ?_⟩
    · have h := congrArg D.norm hy
      simp only [nadd, nneg, D.norm_act] at h
      show D.F (D.norm y1) = D.norm y1 ∧ ∀ τ : D.G, D.act τ (D.norm y1) = D.norm y1
      refine ⟨?_, fun τ => D.act_norm τ y1⟩
      rw [D.norm_comm_F]
      linear_combination (norm := abel) h
    · intro y2 hdw2
      obtain ⟨_, hy2⟩ := (hDw σ piL y2).mp hdw2
      refine (hMod _ _).mpr ⟨y1 + -y2, ?_, ?_⟩
      · simp only [Fadd, Fneg]
        linear_combination (norm := abel) hy - hy2
      · simp only [nadd, nneg]
        abel
    · intro p2 _ hvp2
      have hw : D.val (p2 + -piL) = 0 := by
        have h1 := vadd p2 (-piL)
        have h2 := vneg piL
        omega
      obtain ⟨c, hc0, hc⟩ := surj _ hw
      have hc' : D.act σ (D.F c) + -(D.act σ c) = D.act σ p2 + -(D.act σ piL) := by
        have h := congrArg (D.act σ) hc
        simpa only [aadd, aneg] using h
      refine ⟨y1 + D.act σ c + -c, (hDw _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 := vadd (y1 + D.act σ c) (-c)
        have h2 := vadd y1 (D.act σ c)
        have h3 := vneg c
        have h4 := D.act_val σ c
        omega
      · simp only [Fadd, Fneg, D.act_comm_F]
        linear_combination (norm := abel) hy + hc' - hc
      · simp only [nadd, nneg, D.norm_act]
        abel
  · intro D σ τ piL y1 y2 hdw1 hdw2
    obtain ⟨_, hmul, _, vadd, Fadd, aadd, nadd, _, _, hDw⟩ := setup D
    have aneg : ∀ (ρ : D.G) (x : D.M.G), D.act ρ (-x) = -D.act ρ x := fun ρ x =>
      map_neg (AddMonoidHom.mk' (D.act ρ) (aadd ρ)) x
    obtain ⟨hy10, hy1⟩ := (hDw σ piL y1).mp hdw1
    obtain ⟨hy20, hy2⟩ := (hDw τ piL y2).mp hdw2
    have h2' : D.act σ (D.F y2) + -(D.act σ y2) =
        D.act σ (D.act τ piL) + -(D.act σ piL) := by
      have h := congrArg (D.act σ) hy2
      simpa only [aadd, aneg] using h
    simp only [hmul]
    refine ⟨(hDw _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · have h1 := vadd (D.act σ y2) y1
      have h2 := D.act_val σ y2
      omega
    · rw [D.act_comp]
      simp only [Fadd, D.act_comm_F]
      linear_combination (norm := abel) h2' + hy1
    · rw [nadd, D.norm_act, add_comm]
  · intro D
    obtain ⟨_, hmul, _, _, Fadd, _, nadd, _, hMod, _⟩ := setup D
    have Fneg : ∀ x : D.M.G, D.F (-x) = -D.F x := fun x =>
      map_neg (AddMonoidHom.mk' D.F Fadd) x
    have nneg : ∀ x : D.M.G, D.norm (-x) = -D.norm x := fun x =>
      map_neg (AddMonoidHom.mk' D.norm nadd) x
    have F0 : D.F 0 = 0 := map_zero (AddMonoidHom.mk' D.F Fadd)
    have n0 : D.norm 0 = 0 := map_zero (AddMonoidHom.mk' D.norm nadd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      exact (hMod a a).mpr ⟨0, F0, by rw [n0, add_zero]⟩
    · intro a b h
      obtain ⟨l, hl, e⟩ := (hMod a b).mp h
      refine (hMod b a).mpr ⟨-l, by rw [Fneg, hl], ?_⟩
      rw [e, nneg]
      abel
    · intro a b c h1 h2
      obtain ⟨l1, hl1, e1⟩ := (hMod a b).mp h1
      obtain ⟨l2, hl2, e2⟩ := (hMod b c).mp h2
      refine (hMod a c).mpr ⟨l2 + l1, by rw [Fadd, hl2, hl1], ?_⟩
      rw [e1, e2, nadd, add_assoc]
    · intro a1 b1 a2 b2 h1 h2
      obtain ⟨l1, hl1, e1⟩ := (hMod a1 b1).mp h1
      obtain ⟨l2, hl2, e2⟩ := (hMod a2 b2).mp h2
      simp only [hmul]
      refine (hMod _ _).mpr ⟨l1 + l2, by rw [Fadd, hl1, hl2], ?_⟩
      rw [e1, e2, nadd]
      abel
