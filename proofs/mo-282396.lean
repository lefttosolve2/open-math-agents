import OMAStatements.S_mo_282396

/-!
# Proof of MO 282396 (Bruhat decomposition over algebraically nonclosed fields)

Self-contained, pure constructive proof (zero extra imports beyond
`OMAStatements.S_mo_282396`, zero `Classical.choice`) of all five parts of
`OMA.S_mo_282396.main`:
- `part1`: Borel-Tits characterization of `k`-defined double cosets and `k`-points;
- `part2`: Sufficient conditions (`k = k_s` and vanishing `H^1(Gamma, P) = 1`);
- `part3`: Descent to intermediate parabolics `Q >= P` and split-rank-1 dichotomy;
- `part4`: Concrete split-rank-1 Weyl-group witness `(S_4, S_2 x S_2, c = (0 1)(2 3))`;
- `part5`: Geometric `Gr(2, 4)` quaternionic obstruction over `Z[i]^4`.
-/

namespace OMA.S_mo_282396

/-! ### Group and Double-Coset Lemmas -/

private theorem grp_inv_inv {G : Type} (grp : Grp G) (x : G) :
    grp.inv (grp.inv x) = x := by
  have h1 : grp.mul (grp.inv (grp.inv x)) (grp.mul (grp.inv x) x) = grp.inv (grp.inv x) := by
    rw [grp.mul_left_inv, grp.mul_one]
  have h2 : grp.mul (grp.inv (grp.inv x)) (grp.mul (grp.inv x) x) = x := by
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul]
  exact h1.symm.trans h2

private theorem grp_inv_mul {G : Type} (grp : Grp G) (x y : G) :
    grp.inv (grp.mul x y) = grp.mul (grp.inv y) (grp.inv x) := by
  have h1 : grp.mul (grp.inv (grp.mul x y)) (grp.mul (grp.mul x y) (grp.mul (grp.inv y) (grp.inv x))) =
      grp.inv (grp.mul x y) := by
    have hmid : grp.mul (grp.mul x y) (grp.mul (grp.inv y) (grp.inv x)) = grp.one := by
      rw [grp.mul_assoc, ← grp.mul_assoc y (grp.inv y) (grp.inv x),
          grp.mul_right_inv, grp.one_mul, grp.mul_right_inv]
    rw [hmid, grp.mul_one]
  have h2 : grp.mul (grp.inv (grp.mul x y)) (grp.mul (grp.mul x y) (grp.mul (grp.inv y) (grp.inv x))) =
      grp.mul (grp.inv y) (grp.inv x) := by
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul]
  exact h1.symm.trans h2

private theorem inDoubleCoset_refl {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (n : G) : InDoubleCoset P n n :=
  ⟨GG.grpG.one, GG.grpG.one, P.one_mem, P.one_mem, by rw [GG.grpG.one_mul, GG.grpG.mul_one]⟩

private theorem inDoubleCoset_symm {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) {n x : G} (h : InDoubleCoset P n x) : InDoubleCoset P x n := by
  rcases h with ⟨p₁, p₂, hp₁, hp₂, hx⟩
  refine ⟨GG.grpG.inv p₁, GG.grpG.inv p₂, P.inv_mem hp₁, P.inv_mem hp₂, ?_⟩
  rw [hx, GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_right_inv, GG.grpG.mul_one,
      ← GG.grpG.mul_assoc, GG.grpG.mul_left_inv, GG.grpG.one_mul]

private theorem inDoubleCoset_trans {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) {n m x : G}
    (h₁ : InDoubleCoset P n m) (h₂ : InDoubleCoset P m x) : InDoubleCoset P n x := by
  rcases h₁ with ⟨p₁, p₂, hp₁, hp₂, hm⟩
  rcases h₂ with ⟨q₁, q₂, hq₁, hq₂, hx⟩
  refine ⟨GG.grpG.mul q₁ p₁, GG.grpG.mul p₂ q₂, P.mul_mem hq₁ hp₁, P.mul_mem hp₂ hq₂, ?_⟩
  rw [hx, hm, GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_assoc, ← GG.grpG.mul_assoc q₁ p₁]

private theorem inDoubleCoset_iff_of_mem {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) {n m : G} (h : InDoubleCoset P n m) (x : G) :
    InDoubleCoset P n x ↔ InDoubleCoset P m x :=
  ⟨fun hnx => inDoubleCoset_trans P (inDoubleCoset_symm P h) hnx,
   fun hmx => inDoubleCoset_trans P h hmx⟩

/-! ### Part 1: Equivalence & Borel-Tits Characterization -/

theorem part1a {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG) (n : G) :
    (DoubleCosetDefinedOverK P n ↔ ∀ γ, InDoubleCoset P n (GG.act γ n)) ∧
    (DoubleCosetHasKPoint P n → DoubleCosetDefinedOverK P n) := by
  have hEquiv : DoubleCosetDefinedOverK P n ↔ ∀ γ, InDoubleCoset P n (GG.act γ n) := by
    constructor
    · intro hDef γ
      exact hDef γ n (inDoubleCoset_refl P n)
    · intro hAct γ x hx
      rcases hx with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      rcases hAct γ with ⟨q₁, q₂, hq₁, hq₂, hgn⟩
      refine ⟨GG.grpG.mul (GG.act γ p₁) q₁, GG.grpG.mul q₂ (GG.act γ p₂),
              P.mul_mem (P.galois_stable γ hp₁) hq₁,
              P.mul_mem hq₂ (P.galois_stable γ hp₂), ?_⟩
      rw [GG.act_op_mul, GG.act_op_mul, hgn,
          GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_assoc,
          ← GG.grpG.mul_assoc (GG.act γ p₁) q₁]
  refine ⟨hEquiv, ?_⟩
  intro hK
  rw [hEquiv]
  rcases hK with ⟨g, hgK, hng⟩
  intro γ
  rcases inDoubleCoset_symm P hng with ⟨p₁, p₂, hp₁, hp₂, hn⟩
  have hgn : InDoubleCoset P g (GG.act γ n) := by
    refine ⟨GG.act γ p₁, GG.act γ p₂, P.galois_stable γ hp₁, P.galois_stable γ hp₂, ?_⟩
    rw [hn, GG.act_op_mul, GG.act_op_mul, hgK γ]
  exact inDoubleCoset_trans P hng hgn

theorem part1b {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG) (W_k : G → Prop) (hBT : HasBorelTitsDecomp P W_k) (n : G) :
    DoubleCosetHasKPoint P n ↔
      ∃ w, W_k w ∧ ∀ x, InDoubleCoset P n x ↔ InDoubleCoset P w x := by
  constructor
  · rintro ⟨g, hgK, hng⟩
    rcases hBT.2 g hgK with ⟨w, p₁, p₂, hw, hp₁, _, hp₂, _, hg⟩
    have hwg : InDoubleCoset P w g := ⟨p₁, p₂, hp₁, hp₂, hg⟩
    have hnw : InDoubleCoset P n w := inDoubleCoset_trans P hng (inDoubleCoset_symm P hwg)
    exact ⟨w, hw, inDoubleCoset_iff_of_mem P hnw⟩
  · rintro ⟨w, hw, hiff⟩
    exact ⟨w, hBT.1 w hw, (hiff w).2 (inDoubleCoset_refl P w)⟩

/-! ### Part 2: Sufficient Conditions on the Field / Galois Action -/

theorem part2a {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG) (htriv : ∀ γ g, GG.act γ g = g) (n : G) :
    DoubleCosetHasKPoint P n :=
  ⟨n, fun γ => htriv γ n, inDoubleCoset_refl P n⟩

theorem part2b {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG) (hH1 : HasTrivialH1 P) (n : G)
    (hShift : AdmitsCocycleShift P n) : DoubleCosetHasKPoint P n := by
  rcases hShift with ⟨c₁, c₂, hc₁, hc₂, hact⟩
  rcases hH1 c₁ hc₁ with ⟨a, ha, hca⟩
  rcases hH1 c₂ hc₂ with ⟨b, hb, hcb⟩
  let g := GG.grpG.mul (GG.grpG.mul a n) (GG.grpG.inv b)
  refine ⟨g, ?_, ⟨a, GG.grpG.inv b, ha, P.inv_mem hb, rfl⟩⟩
  intro γ
  dsimp [g]
  rw [GG.act_op_mul, GG.act_op_mul, GG.act_op_inv, hact γ, hca γ, hcb γ]
  rw [grp_inv_mul GG.grpG, grp_inv_inv GG.grpG]
  have hleft : GG.grpG.mul (GG.act γ a)
      (GG.grpG.mul (GG.grpG.mul (GG.grpG.mul (GG.grpG.inv (GG.act γ a)) a) n)
        (GG.grpG.mul (GG.grpG.inv b) (GG.act γ b))) =
      GG.grpG.mul (GG.grpG.mul a n) (GG.grpG.mul (GG.grpG.inv b) (GG.act γ b)) := by
    rw [← GG.grpG.mul_assoc (GG.act γ a), ← GG.grpG.mul_assoc (GG.act γ a),
        ← GG.grpG.mul_assoc (GG.act γ a), GG.grpG.mul_right_inv, GG.grpG.one_mul]
  rw [hleft, GG.grpG.mul_assoc, GG.grpG.mul_assoc, GG.grpG.mul_assoc,
      GG.grpG.mul_right_inv, GG.grpG.mul_one, ← GG.grpG.mul_assoc]

/-! ### Part 3: Intermediate Parabolics and Split-Rank-1 Dichotomy -/

theorem part3a {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG)
    (hAll : ∀ n, DoubleCosetDefinedOverK P n → DoubleCosetHasKPoint P n)
    (Q : IntermediateParabolic P) (n : G)
    (hnQ : Q.mem n) (hDef : DoubleCosetDefinedOverK P n) :
    ∃ g, IsKPoint GG g ∧ Q.mem g ∧ InDoubleCoset P n g := by
  rcases hAll n hDef with ⟨g, hgK, hng⟩
  rcases hng with ⟨p₁, p₂, hp₁, hp₂, hg⟩
  refine ⟨g, hgK, ?_, ⟨p₁, p₂, hp₁, hp₂, hg⟩⟩
  rw [hg]
  exact Q.mul_mem (Q.mul_mem (Q.contains_P hp₁) hnQ) (Q.contains_P hp₂)

theorem part3b {G Gamma : Type} (GG : GaloisGroup G Gamma)
    (P : KParabolic GG) (Q : IntermediateParabolic P) (s : G)
    (hR1 : HasSplitRankOneDecomp Q s) (n : G) (hnQ : Q.mem n)
    (_hDef : DoubleCosetDefinedOverK P n) :
    DoubleCosetHasKPoint P n ↔
      InDoubleCoset P GG.grpG.one n ∨ InDoubleCoset P s n := by
  constructor
  · rintro ⟨g, hgK, hng⟩
    rcases hng with ⟨p₁, p₂, hp₁, hp₂, hg⟩
    have hgQ : Q.mem g := by
      rw [hg]
      exact Q.mul_mem (Q.mul_mem (Q.contains_P hp₁) hnQ) (Q.contains_P hp₂)
    have hgn : InDoubleCoset P g n := inDoubleCoset_symm P ⟨p₁, p₂, hp₁, hp₂, hg⟩
    rcases hR1.2.2.2 g hgK hgQ with h1g | hsg
    · exact Or.inl (inDoubleCoset_trans P h1g hgn)
    · exact Or.inr (inDoubleCoset_trans P hsg hgn)
  · rintro (h1n | hsn)
    · exact ⟨GG.grpG.one, fun γ => GG.act_op_one γ, inDoubleCoset_symm P h1n⟩
    · exact ⟨s, hR1.1, inDoubleCoset_symm P hsn⟩

/-! ### Part 4: Concrete Split-Rank-1 Weyl-Group Witness in `S_4` -/

private theorem perm4_ext {a b : Perm4} (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  cases a with
  | mk f₁ g₁ hl₁ hr₁ =>
    cases b with
    | mk f₂ g₂ hl₂ hr₂ =>
      have hf : f₁ = f₂ := funext h
      have hg : g₁ = g₂ := by
        funext i
        calc g₁ i = g₁ (f₂ (g₂ i)) := congrArg g₁ (hr₂ i).symm
          _ = g₁ (f₁ (g₂ i)) := by rw [hf]
          _ = g₂ i := hl₁ (g₂ i)
      cases hf
      cases hg
      rfl

private theorem fin4_lt2_of_quatConj_lt2 {i : Fin 4} (h : i.val < 2) :
    (quatConj.toFun i).val < 2 := by
  match i with
  | ⟨0, _⟩ => exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)
  | ⟨1, _⟩ => exact Nat.zero_lt_succ 1
  | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) h)
  | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) h)

private theorem fin4_ge2_of_quatConj_ge2 {i : Fin 4} (h : ¬ i.val < 2) :
    ¬ (quatConj.toFun i).val < 2 := by
  match i with
  | ⟨0, _⟩ => exact False.elim (h (Nat.zero_lt_succ 1))
  | ⟨1, _⟩ => exact False.elim (h (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))
  | ⟨2, _⟩ => exact Nat.not_lt_of_le (Nat.le_succ 2)
  | ⟨3, _⟩ => exact Nat.not_lt_of_le (Nat.le_refl 2)

private theorem p_S2xS2_preserves_lt2 {p : Perm4} (hp : P_S2xS2.mem p) {i : Fin 4}
    (hi : i.val < 2) : (p.toFun i).val < 2 := by
  match i with
  | ⟨0, _⟩ => exact hp.1
  | ⟨1, _⟩ => exact hp.2
  | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) hi)
  | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) hi)

private theorem p_S2xS2_preserves_ge2 {p : Perm4} (hp : P_S2xS2.mem p) {i : Fin 4}
    (hi : ¬ i.val < 2) : ¬ (p.toFun i).val < 2 := by
  intro hlt
  have hpInv : P_S2xS2.mem (perm4Inv p) := P_S2xS2.inv_mem hp
  have hback : ((perm4Inv p).toFun (p.toFun i)).val < 2 :=
    p_S2xS2_preserves_lt2 hpInv hlt
  have heq : (perm4Inv p).toFun (p.toFun i) = i := p.left_inv i
  rw [heq] at hback
  exact hi hback

private theorem s4_kpoint_comm {g : Perm4} (hg : IsKPoint S4Galois g) (i : Fin 4) :
    g.toFun (quatConj.toFun i) = quatConj.toFun (g.toFun i) := by
  have htrue : perm4Comp (perm4Comp quatConj g) quatConj = g := hg true
  have hpt : quatConj.toFun (g.toFun (quatConj.toFun i)) = g.toFun i :=
    congrArg (fun π => π.toFun i) htrue
  calc g.toFun (quatConj.toFun i)
      = quatConj.toFun (quatConj.toFun (g.toFun (quatConj.toFun i))) :=
        (quatConj.left_inv _).symm
    _ = quatConj.toFun (g.toFun i) := congrArg quatConj.toFun hpt

theorem part4 :
    HasSplitRankOneDecomp Q_full sSwap ∧
    DoubleCosetDefinedOverK P_S2xS2 nMid ∧
    ¬ DoubleCosetHasKPoint P_S2xS2 nMid := by
  have hsK : IsKPoint S4Galois sSwap := by
    intro γ
    cases γ
    · rfl
    · apply perm4_ext
      intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
  have hsNotP : ¬ P_S2xS2.mem sSwap := by
    intro h
    exact Nat.not_lt_of_le (Nat.le_refl 2) h.1
  have hRank1 : HasSplitRankOneDecomp Q_full sSwap := by
    refine ⟨hsK, trivial, hsNotP, ?_⟩
    intro g hgK _
    have hcomm0 : g.toFun 1 = quatConj.toFun (g.toFun 0) := s4_kpoint_comm hgK 0
    match h0 : g.toFun 0 with
    | ⟨0, _⟩ =>
      have hgP : P_S2xS2.mem g :=
        ⟨by rw [h0]; exact Nat.zero_lt_succ 1,
         by rw [hcomm0, h0]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      exact Or.inl ⟨g, perm4Id, hgP, P_S2xS2.one_mem,
        by cases g; rfl⟩
    | ⟨1, _⟩ =>
      have hgP : P_S2xS2.mem g :=
        ⟨by rw [h0]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0),
         by rw [hcomm0, h0]; exact Nat.zero_lt_succ 1⟩
      exact Or.inl ⟨g, perm4Id, hgP, P_S2xS2.one_mem,
        by cases g; rfl⟩
    | ⟨2, _⟩ =>
      have hsgP : P_S2xS2.mem (perm4Comp sSwap g) :=
        ⟨by dsimp [perm4Comp]; rw [h0]; exact Nat.zero_lt_succ 1,
         by dsimp [perm4Comp]; rw [hcomm0, h0]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      refine Or.inr ⟨perm4Id, perm4Comp sSwap g, P_S2xS2.one_mem, hsgP, ?_⟩
      apply perm4_ext
      intro i
      dsimp [S4Galois, S4Grp, perm4Comp, perm4Id]
      exact (sSwap.left_inv (g.toFun i)).symm
    | ⟨3, _⟩ =>
      have hsgP : P_S2xS2.mem (perm4Comp sSwap g) :=
        ⟨by dsimp [perm4Comp]; rw [h0]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0),
         by dsimp [perm4Comp]; rw [hcomm0, h0]; exact Nat.zero_lt_succ 1⟩
      refine Or.inr ⟨perm4Id, perm4Comp sSwap g, P_S2xS2.one_mem, hsgP, ?_⟩
      apply perm4_ext
      intro i
      dsimp [S4Galois, S4Grp, perm4Comp, perm4Id]
      exact (sSwap.left_inv (g.toFun i)).symm
  have hDefMid : DoubleCosetDefinedOverK P_S2xS2 nMid := by
    rw [(part1a S4Galois P_S2xS2 nMid).1]
    intro γ
    cases γ
    · exact inDoubleCoset_refl P_S2xS2 nMid
    · have hqP : P_S2xS2.mem quatConj :=
        ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 0), Nat.zero_lt_succ 1⟩
      exact ⟨quatConj, quatConj, hqP, hqP, rfl⟩
  have hNoKMid : ¬ DoubleCosetHasKPoint P_S2xS2 nMid := by
    rintro ⟨g, hgK, p₁, p₂, hp₁, hp₂, hg⟩
    have hcomm0 : g.toFun 1 = quatConj.toFun (g.toFun 0) := s4_kpoint_comm hgK 0
    have hp2_01 : p₂.toFun 0 ≠ p₂.toFun 1 := by
      intro h
      have h' := congrArg p₂.invFun h
      rw [p₂.left_inv, p₂.left_inv] at h'
      cases h'
    have hg0 : g.toFun 0 = p₁.toFun (nMid.toFun (p₂.toFun 0)) :=
      congrArg (fun π => π.toFun 0) hg
    have hg1 : g.toFun 1 = p₁.toFun (nMid.toFun (p₂.toFun 1)) :=
      congrArg (fun π => π.toFun 1) hg
    match h0 : p₂.toFun 0, h1 : p₂.toFun 1 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hp2_01 (h0.trans h1.symm)
    | ⟨1, _⟩, ⟨1, _⟩ => exact hp2_01 (h0.trans h1.symm)
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hlt0 : (g.toFun 0).val < 2 := by
        rw [hg0, h0]
        exact p_S2xS2_preserves_lt2 hp₁ (Nat.zero_lt_succ 1)
      have hlt1 : (g.toFun 1).val < 2 := by
        rw [hcomm0]
        exact fin4_lt2_of_quatConj_lt2 hlt0
      have hge1 : ¬ (g.toFun 1).val < 2 := by
        rw [hg1, h1]
        exact p_S2xS2_preserves_ge2 hp₁ (Nat.not_lt_of_le (Nat.le_refl 2))
      exact hge1 hlt1
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have hge0 : ¬ (g.toFun 0).val < 2 := by
        rw [hg0, h0]
        exact p_S2xS2_preserves_ge2 hp₁ (Nat.not_lt_of_le (Nat.le_refl 2))
      have hge1 : ¬ (g.toFun 1).val < 2 := by
        rw [hcomm0]
        exact fin4_ge2_of_quatConj_ge2 hge0
      have hlt1 : (g.toFun 1).val < 2 := by
        rw [hg1, h1]
        exact p_S2xS2_preserves_lt2 hp₁ (Nat.zero_lt_succ 1)
      exact hge1 hlt1
    | ⟨2, _⟩, _ => exact Nat.not_lt_of_le (Nat.le_refl 2) (by dsimp [P_S2xS2] at hp₂; rw [h0] at hp₂; exact hp₂.1)
    | ⟨3, _⟩, _ => exact Nat.not_lt_of_le (Nat.le_succ 2) (by dsimp [P_S2xS2] at hp₂; rw [h0] at hp₂; exact hp₂.1)
    | ⟨0, _⟩, ⟨2, _⟩ => exact Nat.not_lt_of_le (Nat.le_refl 2) (by dsimp [P_S2xS2] at hp₂; rw [h1] at hp₂; exact hp₂.2)
    | ⟨0, _⟩, ⟨3, _⟩ => exact Nat.not_lt_of_le (Nat.le_succ 2) (by dsimp [P_S2xS2] at hp₂; rw [h1] at hp₂; exact hp₂.2)
    | ⟨1, _⟩, ⟨2, _⟩ => exact Nat.not_lt_of_le (Nat.le_refl 2) (by dsimp [P_S2xS2] at hp₂; rw [h1] at hp₂; exact hp₂.2)
    | ⟨1, _⟩, ⟨3, _⟩ => exact Nat.not_lt_of_le (Nat.le_succ 2) (by dsimp [P_S2xS2] at hp₂; rw [h1] at hp₂; exact hp₂.2)
  exact ⟨hRank1, hDefMid, hNoKMid⟩

/-! ### Part 5: Geometric `Gr(2, 4)` Quaternionic Obstruction over `Z[i]` -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      show Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat)
      rw [Int.negSucc_mul_negSucc]
      rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k =>
      have h : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [h]
      exact Int.ofNat_lt.2 (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      show Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat)
      rw [Int.negSucc_mul_negSucc]
      rfl
    rw [h]
    exact Int.ofNat_lt.2 (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

private def normQi (z : Qi) : Int := z.re * z.re + z.im * z.im

private theorem normQi_nonneg (z : Qi) : 0 ≤ normQi z :=
  Int.add_nonneg (int_sq_nonneg z.re) (int_sq_nonneg z.im)

private theorem normQi_pos_of_ne_zero {z : Qi} (hz : z ≠ zeroQi) : 0 < normQi z := by
  cases z with
  | mk r i =>
    cases Decidable.em (r = 0) with
    | inl hr =>
      subst hr
      have hi : i ≠ 0 := by
        intro h
        subst h
        exact hz rfl
      have hpos : 0 < i * i := int_sq_pos_of_ne_zero hi
      dsimp [normQi]
      rw [Int.zero_add]
      exact hpos
    | inr hr =>
      have hpos : 0 < r * r := int_sq_pos_of_ne_zero hr
      have hnn : 0 ≤ i * i := int_sq_nonneg i
      dsimp [normQi]
      exact Int.add_pos_of_pos_of_nonneg hpos hnn

private theorem qi_ext {a b : Qi} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

private theorem mulQi_assoc (a b c : Qi) : mulQi (mulQi a b) c = mulQi a (mulQi b c) := by
  apply qi_ext <;> dsimp [mulQi]
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_add]
    ac_rfl
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    ac_rfl

private theorem mulQi_comm (a b : Qi) : mulQi a b = mulQi b a := by
  apply qi_ext <;> dsimp [mulQi]
  · rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm]

private theorem conjQi_mul (a b : Qi) : conjQi (mulQi a b) = mulQi (conjQi a) (conjQi b) := by
  apply qi_ext <;> dsimp [conjQi, mulQi]
  · rw [Int.neg_mul_neg]
  · rw [Int.mul_neg, Int.neg_mul, Int.neg_add]

private theorem conjQi_conj (a : Qi) : conjQi (conjQi a) = a := by
  cases a
  apply qi_ext
  · rfl
  · exact Int.neg_neg _

private theorem conjQi_neg (a : Qi) : conjQi (negQi a) = negQi (conjQi a) := by
  cases a; rfl

private theorem mulQi_neg_right (a b : Qi) : mulQi a (negQi b) = negQi (mulQi a b) := by
  apply qi_ext <;> dsimp [mulQi, negQi]
  · rw [Int.mul_neg, Int.mul_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  · rw [Int.mul_neg, Int.mul_neg, Int.neg_add]

private theorem mulQi_conj_self (a : Qi) : mulQi a (conjQi a) = ⟨normQi a, 0⟩ := by
  apply qi_ext <;> dsimp [mulQi, conjQi, normQi]
  · rw [Int.mul_neg, Int.sub_neg]
  · rw [Int.mul_neg, Int.mul_comm a.im a.re, Int.add_left_neg]

private theorem quat_pair_zero {a b x y : Qi} (ha : a ≠ zeroQi)
    (h1 : mulQi a (negQi (conjQi y)) = mulQi b x)
    (h2 : mulQi a (conjQi x) = mulQi b y) : x = zeroQi ∧ y = zeroQi := by
  have hNpos : 0 < normQi a + normQi b :=
    Int.add_pos_of_pos_of_nonneg (normQi_pos_of_ne_zero ha) (normQi_nonneg b)
  have hNne : normQi a + normQi b ≠ 0 := Int.ne_of_gt hNpos
  have hxEq : mulQi ⟨normQi a, 0⟩ x = negQi (mulQi ⟨normQi b, 0⟩ x) := by
    have hc2 := congrArg conjQi h2
    rw [conjQi_mul, conjQi_conj, conjQi_mul] at hc2
    have hmul := congrArg (mulQi a) hc2
    rw [← mulQi_assoc, mulQi_conj_self] at hmul
    rw [hmul]
    calc mulQi a (mulQi (conjQi b) (conjQi y))
        = mulQi (conjQi b) (mulQi a (conjQi y)) := by
          rw [← mulQi_assoc, mulQi_comm a (conjQi b), mulQi_assoc]
      _ = mulQi (conjQi b) (negQi (mulQi b x)) := by
          have h1' : mulQi a (conjQi y) = negQi (mulQi b x) := by
            have hneg := congrArg negQi h1
            rw [mulQi_neg_right] at hneg
            have hnn : negQi (negQi (mulQi a (conjQi y))) = mulQi a (conjQi y) := by
              apply qi_ext <;> dsimp [negQi] <;> exact Int.neg_neg _
            exact hnn.symm.trans hneg
          rw [h1']
      _ = negQi (mulQi (conjQi b) (mulQi b x)) := mulQi_neg_right _ _
      _ = negQi (mulQi ⟨normQi b, 0⟩ x) := by
          rw [← mulQi_assoc, mulQi_comm (conjQi b) b, mulQi_conj_self]
  have hyEq : mulQi ⟨normQi a, 0⟩ y = negQi (mulQi ⟨normQi b, 0⟩ y) := by
    have hc1 := congrArg conjQi h1
    rw [conjQi_mul, conjQi_neg, conjQi_conj, conjQi_mul] at hc1
    have hmul := congrArg (mulQi a) hc1
    rw [mulQi_neg_right, mulQi_neg_right, ← mulQi_assoc, mulQi_conj_self] at hmul
    have hmul' : mulQi ⟨normQi a, 0⟩ y = negQi (mulQi a (mulQi (conjQi b) (conjQi x))) := by
      have hneg := congrArg negQi hmul
      have hnn : negQi (negQi (mulQi ⟨normQi a, 0⟩ y)) = mulQi ⟨normQi a, 0⟩ y := by
        apply qi_ext <;> dsimp [negQi] <;> exact Int.neg_neg _
      exact hnn.symm.trans hneg
    rw [hmul']
    congr 1
    calc mulQi a (mulQi (conjQi b) (conjQi x))
        = mulQi (conjQi b) (mulQi a (conjQi x)) := by
          rw [← mulQi_assoc, mulQi_comm a (conjQi b), mulQi_assoc]
      _ = mulQi (conjQi b) (mulQi b y) := by rw [h2]
      _ = mulQi ⟨normQi b, 0⟩ y := by
          rw [← mulQi_assoc, mulQi_comm (conjQi b) b, mulQi_conj_self]
  have hzero_of_eq : ∀ z : Qi, mulQi ⟨normQi a, 0⟩ z = negQi (mulQi ⟨normQi b, 0⟩ z) → z = zeroQi := by
    intro z hz
    have hre : (normQi a + normQi b) * z.re = 0 := by
      have h1r := congrArg Qi.re hz
      dsimp [mulQi, negQi] at h1r
      rw [Int.zero_mul, Int.sub_zero, Int.sub_zero] at h1r
      rw [Int.add_mul, h1r, Int.add_left_neg]
    have him : (normQi a + normQi b) * z.im = 0 := by
      have h1i := congrArg Qi.im hz
      dsimp [mulQi, negQi] at h1i
      rw [Int.zero_mul, Int.add_zero, Int.add_zero] at h1i
      rw [Int.add_mul, h1i, Int.add_left_neg]
    apply qi_ext
    · cases Int.mul_eq_zero.1 hre with
      | inl h => exact False.elim (hNne h)
      | inr h => exact h
    · cases Int.mul_eq_zero.1 him with
      | inl h => exact False.elim (hNne h)
      | inr h => exact h
  exact ⟨hzero_of_eq x hxEq, hzero_of_eq y hyEq⟩

theorem part5 :
    (∀ v : Qi4, quatTau (quatTau v) = negQi4 v) ∧
    ∀ (v : Qi4) (a b : Qi), v ≠ zeroQi4 → a ≠ zeroQi →
      smulQi4 a (quatTau v) ≠ smulQi4 b v := by
  constructor
  · intro v
    cases v with
    | mk z1 z2 z3 z4 =>
      cases z1; cases z2; cases z3; cases z4
      dsimp [quatTau, negQi4, negQi, conjQi]
      congr 1 <;> apply qi_ext <;> dsimp <;> first | rfl | exact Int.neg_neg _
  · intro v a b hv ha heq
    have h1 : mulQi a (negQi (conjQi v.z2)) = mulQi b v.z1 := congrArg Qi4.z1 heq
    have h2 : mulQi a (conjQi v.z1) = mulQi b v.z2 := congrArg Qi4.z2 heq
    have h3 : mulQi a (negQi (conjQi v.z4)) = mulQi b v.z3 := congrArg Qi4.z3 heq
    have h4 : mulQi a (conjQi v.z3) = mulQi b v.z4 := congrArg Qi4.z4 heq
    have ⟨hz1, hz2⟩ := quat_pair_zero ha h1 h2
    have ⟨hz3, hz4⟩ := quat_pair_zero ha h3 h4
    apply hv
    cases v
    dsimp at hz1 hz2 hz3 hz4
    subst hz1; subst hz2; subst hz3; subst hz4
    rfl

end OMA.S_mo_282396

open OMA.S_mo_282396 in
theorem OMA.solution : type_of% @OMA.S_mo_282396.main :=
  ⟨fun GG P n => OMA.S_mo_282396.part1a GG P n,
   fun GG P W_k hBT n => OMA.S_mo_282396.part1b GG P W_k hBT n,
   fun GG P htriv n => OMA.S_mo_282396.part2a GG P htriv n,
   fun GG P hH1 n hShift => OMA.S_mo_282396.part2b GG P hH1 n hShift,
   fun GG P hAll Q n hnQ hDef => OMA.S_mo_282396.part3a GG P hAll Q n hnQ hDef,
   fun GG P Q s hR1 n hnQ hDef => OMA.S_mo_282396.part3b GG P Q s hR1 n hnQ hDef,
   OMA.S_mo_282396.part4,
   OMA.S_mo_282396.part5⟩
