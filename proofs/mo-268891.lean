import OMAStatements.S_mo_268891
import Mathlib.Tactic

/-
Crux: ∀ (D : DioperadPreLie) (p q r : Nat) (x y z : D.A),
  D.isHom p x → D.isHom q y → D.isHom r z →
  dioBracket D p (q + r) x (dioBracket D q r y z) =
    D.add (dioBracket D (p + q) r (dioBracket D p q x y) z)
      (signAct D.neg (p * q) (dioBracket D q (p + r) y (dioBracket D p r x z))).
-/

open OMA.S_mo_268891

private instance dioAddCommGroup (D : DioperadPreLie) : AddCommGroup D.A where
  add := D.add
  add_assoc := D.add_assoc
  zero := D.zero
  zero_add := D.zero_add
  add_zero x := (D.add_comm x D.zero).trans (D.zero_add x)
  neg := D.neg
  neg_add_cancel x := (D.add_comm (D.neg x) x).trans (D.add_neg x)
  add_comm := D.add_comm
  nsmul := @nsmulRec D.A ⟨D.zero⟩ ⟨D.add⟩
  zsmul := @zsmulRec D.A ⟨D.zero⟩ ⟨D.add⟩ ⟨D.neg⟩ (@nsmulRec D.A ⟨D.zero⟩ ⟨D.add⟩)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private theorem signFormula (D : DioperadPreLie) (k : Nat) (x : D.A) :
    signAct D.neg k x = if k % 2 = 0 then x else -x := rfl

private theorem signAdd (D : DioperadPreLie) (k : Nat) (x y : D.A) :
    signAct D.neg k (x + y) = signAct D.neg k x + signAct D.neg k y := by
  by_cases h : k % 2 = 0 <;> simp [signFormula, h, add_comm]

private theorem signZero (D : DioperadPreLie) (k : Nat) :
    signAct D.neg k 0 = 0 := by
  by_cases h : k % 2 = 0 <;> simp [signFormula, h]

private theorem signTwice (D : DioperadPreLie) (k : Nat) (x : D.A) :
    signAct D.neg k (signAct D.neg k x) = x := by
  by_cases h : k % 2 = 0 <;> simp [signFormula, h]

private theorem dioSignHom (D : DioperadPreLie) (p k : Nat) (x : D.A)
    (hx : D.isHom p x) : D.isHom p (signAct D.neg k x) := by
  by_cases h : k % 2 = 0
  · simpa [signAct, h] using hx
  · simpa [signAct, h] using D.hom_neg p x hx

private theorem compAddL (D : DioperadPreLie) (x y z : D.A) :
    D.comp (x + y) z = D.comp x z + D.comp y z :=
  D.comp_add_left x y z

private theorem compAddR (D : DioperadPreLie) (x y z : D.A) :
    D.comp x (y + z) = D.comp x y + D.comp x z :=
  D.comp_add_right x y z

private theorem compZeroL (D : DioperadPreLie) (x : D.A) : D.comp 0 x = 0 := by
  have h : D.comp 0 x + 0 = D.comp 0 x + D.comp 0 x := by
    simpa only [zero_add, add_zero] using compAddL D 0 0 x
  exact (add_left_cancel h).symm

private theorem compZeroR (D : DioperadPreLie) (x : D.A) : D.comp x 0 = 0 := by
  have h : D.comp x 0 + 0 = D.comp x 0 + D.comp x 0 := by
    simpa only [zero_add, add_zero] using compAddR D x 0 0
  exact (add_left_cancel h).symm

private theorem compNegL (D : DioperadPreLie) (x y : D.A) :
    D.comp (-x) y = -(D.comp x y) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← compAddL, neg_add_cancel, compZeroL]

private theorem compNegR (D : DioperadPreLie) (x y : D.A) :
    D.comp x (-y) = -(D.comp x y) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← compAddR, neg_add_cancel, compZeroR]

private theorem bracketFormula (D : DioperadPreLie) (p q : Nat) (x y : D.A) :
    dioBracket D p q x y = D.comp x y - signAct D.neg (p * q) (D.comp y x) := rfl

private theorem bracketSkew (D : DioperadPreLie) (p q : Nat) (x y : D.A) :
    dioBracket D p q x y = -signAct D.neg (p * q) (dioBracket D q p y x) := by
  rw [bracketFormula D q p, Nat.mul_comm q p]
  by_cases h : p * q % 2 = 0 <;> simp [bracketFormula, signFormula, h] <;> abel

private def associator (D : DioperadPreLie) (x y z : D.A) : D.A :=
  D.comp (D.comp x y) z - D.comp x (D.comp y z)

private theorem bracketJacobi (D : DioperadPreLie) (p q r : Nat) (x y z : D.A)
    (hx : D.isHom p x) (hy : D.isHom q y) (hz : D.isHom r z) :
    dioBracket D p (q + r) x (dioBracket D q r y z) =
      dioBracket D (p + q) r (dioBracket D p q x y) z +
        signAct D.neg (p * q) (dioBracket D q (p + r) y (dioBracket D p r x z)) := by
  have hxyz : associator D x y z = signAct D.neg (q * r) (associator D x z y) :=
    D.preLie q r x y z hy hz
  have hyxz : associator D y x z = signAct D.neg (p * r) (associator D y z x) :=
    D.preLie p r y x z hx hz
  have hzxy : associator D z x y = signAct D.neg (p * q) (associator D z y x) :=
    D.preLie p q z x y hx hy
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  symm
  apply sub_eq_zero.mp
  calc
    _ = (associator D x y z - signAct D.neg (q * r) (associator D x z y)) -
          signAct D.neg (p * q)
            (associator D y x z - signAct D.neg (p * r) (associator D y z x)) +
          signAct D.neg ((p + q) * r)
            (associator D z x y - signAct D.neg (p * q) (associator D z y x)) := by
      simp only [bracketFormula, associator, signFormula, Nat.mul_mod p q 2,
        Nat.mul_mod p r 2, Nat.mul_mod q r 2, Nat.mul_mod (p + q) r 2,
        Nat.mul_mod q (p + r) 2, Nat.mul_mod p (q + r) 2,
        Nat.add_mod p q 2, Nat.add_mod p r 2, Nat.add_mod q r 2]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;>
        norm_num [hp, hq, hr, sub_eq_add_neg, compAddL, compAddR, compNegL, compNegR] <;>
        abel
    _ = 0 := by rw [hxyz, hyxz, hzxy]; simp [signZero]

private theorem bracketHom (D : DioperadPreLie) (p q : Nat) (x y : D.A)
    (hx : D.isHom p x) (hy : D.isHom q y) : D.isHom (p + q) (dioBracket D p q x y) := by
  have hyx : D.isHom (p + q) (D.comp y x) := by
    rw [Nat.add_comm p q]
    exact D.comp_hom q p y x hy hx
  exact D.hom_add (p + q) _ _ (D.comp_hom p q x y hx hy)
    (D.hom_neg (p + q) _ (dioSignHom D _ _ _ hyx))

private theorem bracketZeroL (D : DioperadPreLie) (p q : Nat) (y : D.A) :
    dioBracket D p q 0 y = 0 := by
  simp [bracketFormula, compZeroL, compZeroR, signZero]

private theorem bracketZeroR (D : DioperadPreLie) (p q : Nat) (x : D.A) :
    dioBracket D p q x 0 = 0 := by
  simp [bracketFormula, compZeroL, compZeroR, signZero]

private theorem diffDeriv (D : DioperadPreLie) (alpha : D.A) (ha : D.isHom 1 alpha)
    (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y) :
    mcDiff D alpha (p + q) (dioBracket D p q x y) =
      dioBracket D (1 + p) q (mcDiff D alpha p x) y +
        signAct D.neg p (dioBracket D p (1 + q) x (mcDiff D alpha q y)) := by
  simpa only [mcDiff, one_mul] using bracketJacobi D 1 p q alpha x y ha hx hy

private theorem diffSquare (D : DioperadPreLie) (alpha : D.A) (ha : D.isHom 1 alpha)
    (haa : D.comp alpha alpha = 0) (p : Nat) (x : D.A) (hx : D.isHom p x) :
    mcDiff D alpha (1 + p) (mcDiff D alpha p x) = 0 := by
  have hself : dioBracket D 1 1 alpha alpha = 0 := by
    simp [bracketFormula, haa, signZero]
  have h : mcDiff D alpha (1 + p) (mcDiff D alpha p x) =
      -mcDiff D alpha (1 + p) (mcDiff D alpha p x) := by
    simpa [mcDiff, hself, bracketZeroL, signFormula] using
      bracketJacobi D 1 1 p alpha alpha x ha ha hx
  exact D.two_torsion_free _ (eq_neg_iff_add_eq_zero.mp h)

private theorem diffAddL (D : DioperadPreLie) (alpha beta : D.A) (p : Nat) (x : D.A) :
    mcDiff D (alpha + beta) p x = mcDiff D alpha p x + mcDiff D beta p x := by
  simp only [mcDiff, bracketFormula, compAddL, compAddR, signAdd]
  abel

private theorem diffAddR (D : DioperadPreLie) (alpha : D.A) (p : Nat) (x y : D.A) :
    mcDiff D alpha p (x + y) = mcDiff D alpha p x + mcDiff D alpha p y := by
  simp only [mcDiff, bracketFormula, compAddL, compAddR, signAdd]
  abel

private theorem diffSign (D : DioperadPreLie) (alpha : D.A) (p k : Nat) (x : D.A) :
    mcDiff D alpha p (signAct D.neg k x) = signAct D.neg k (mcDiff D alpha p x) := by
  by_cases hk : k % 2 = 0 <;> by_cases hp : p % 2 = 0 <;>
    simp [mcDiff, bracketFormula, signFormula, hk, hp, compNegL, compNegR] <;> abel

private theorem compatibleSquare (D : DioperadPreLie) (mu delta : D.A)
    (hmu : D.comp mu mu = 0) (hdelta : D.comp delta delta = 0)
    (hbr : dioBracket D 1 1 mu delta = 0) : D.comp (mu + delta) (mu + delta) = 0 := by
  have hcross : D.comp delta mu + D.comp mu delta = 0 := by
    rw [add_comm]
    simpa [bracketFormula, signFormula] using hbr
  simpa only [compAddL, compAddR, hmu, hdelta, zero_add, add_zero] using hcross

private theorem diffAnticommute (D : DioperadPreLie) (mu delta : D.A)
    (hmu : D.isHom 1 mu) (hdelta : D.isHom 1 delta)
    (hmumu : D.comp mu mu = 0) (hdeltadelta : D.comp delta delta = 0)
    (hsquare : D.comp (mu + delta) (mu + delta) = 0)
    (p : Nat) (x : D.A) (hx : D.isHom p x) :
    mcDiff D mu (1 + p) (mcDiff D delta p x) +
      mcDiff D delta (1 + p) (mcDiff D mu p x) = 0 := by
  have h := diffSquare D (mu + delta) (D.hom_add 1 mu delta hmu hdelta) hsquare p x hx
  rw [add_comm]
  simpa only [diffAddL, diffAddR, diffSquare D mu hmu hmumu p x hx,
    diffSquare D delta hdelta hdeltadelta p x hx, zero_add, add_zero] using h

private theorem bracketCocycle (D : DioperadPreLie) (alpha : D.A) (ha : D.isHom 1 alpha)
    (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y)
    (hc : IsMcCocycle D alpha p x) (hd : IsMcCocycle D alpha q y) :
    IsMcCocycle D alpha (p + q) (dioBracket D p q x y) := by
  change mcDiff D alpha p x = 0 at hc
  change mcDiff D alpha q y = 0 at hd
  change mcDiff D alpha (p + q) (dioBracket D p q x y) = 0
  rw [diffDeriv D alpha ha p q x y hx hy, hc, hd, bracketZeroL, bracketZeroR,
    signZero, zero_add]

private theorem bracketCoboundary (D : DioperadPreLie) (alpha : D.A) (ha : D.isHom 1 alpha)
    (p q : Nat) (x y : D.A) (hx : D.isHom p x)
    (hc : IsMcCocycle D alpha p x) (hd : IsMcCoboundary D alpha q y) :
    IsMcCoboundary D alpha (p + q) (dioBracket D p q x y) := by
  rcases hd with ⟨u, hu, hq, rfl⟩
  change mcDiff D alpha p x = 0 at hc
  have hpq : p + q - 1 = p + (q - 1) := by omega
  have hdegree : 1 + (q - 1) = q := by omega
  refine ⟨signAct D.neg p (dioBracket D p (q - 1) x u), ?_, by omega, ?_⟩
  · rw [hpq]
    exact dioSignHom D _ _ _ (bracketHom D p (q - 1) x u hx hu)
  · rw [hpq, diffSign, diffDeriv D alpha ha p (q - 1) x u hx hu, hc,
      bracketZeroL, zero_add, signTwice, hdegree]

-- The coordinates are f, mu, delta, deltaBad, and the product of mu with deltaBad.
private abbrev ExampleSpace := ℤ × ℤ × ℤ × ℤ × ℤ

private def exampleComp (a b : ExampleSpace) : ExampleSpace :=
  (a.1 * b.1, a.1 * b.2.1, a.1 * b.2.2.1, 0,
    a.1 * b.2.2.2.2 + a.2.1 * b.2.2.2.1)

private def exampleHom (p : Nat) (x : ExampleSpace) : Prop :=
  (x.1 ≠ 0 → p = 0) ∧
  (x.2.1 ≠ 0 → p = 1) ∧
  (x.2.2.1 ≠ 0 → p = 1) ∧
  (x.2.2.2.1 ≠ 0 → p = 1) ∧
  (x.2.2.2.2 ≠ 0 → p = 2)

private def exampleBiHom (m n : Nat) (x : ExampleSpace) : Prop :=
  (x.1 ≠ 0 → m = 1 ∧ n = 1) ∧
  (x.2.1 ≠ 0 → m = 2 ∧ n = 1) ∧
  (x.2.2.1 ≠ 0 → m = 1 ∧ n = 2) ∧
  (x.2.2.2.1 ≠ 0 → m = 1 ∧ n = 2) ∧
  (x.2.2.2.2 ≠ 0 → m = 2 ∧ n = 2)

private theorem addSupport {P : Prop} {a b : ℤ}
    (ha : a ≠ 0 → P) (hb : b ≠ 0 → P) : a + b ≠ 0 → P := by
  intro hab
  by_cases h : a = 0
  · exact hb (by simpa [h] using hab)
  · exact ha h

private theorem mulDegrees {p q i j : Nat} {a b : ℤ}
    (ha : a ≠ 0 → p = i) (hb : b ≠ 0 → q = j) :
    a * b ≠ 0 → p + q = i + j := by
  intro hab
  rw [ha (fun h => hab (by simp [h])), hb (fun h => hab (by simp [h]))]

private theorem mulBiDegrees {m n m' n' i j i' j' : Nat} {a b : ℤ}
    (ha : a ≠ 0 → m = i ∧ n = j) (hb : b ≠ 0 → m' = i' ∧ n' = j') :
    a * b ≠ 0 → m + m' - 1 = i + i' - 1 ∧ n + n' - 1 = j + j' - 1 := by
  intro hab
  obtain ⟨rfl, rfl⟩ := ha (fun h => hab (by simp [h]))
  obtain ⟨rfl, rfl⟩ := hb (fun h => hab (by simp [h]))
  exact ⟨rfl, rfl⟩

private theorem totalDegree {m n i j : Nat} {a : ℤ}
    (h : a ≠ 0 → m = i ∧ n = j) : a ≠ 0 → m + n - 2 = i + j - 2 := by
  intro ha
  obtain ⟨rfl, rfl⟩ := h ha
  rfl

private theorem exampleAssoc (a b c : ExampleSpace) :
    exampleComp (exampleComp a b) c = exampleComp a (exampleComp b c) := by
  simp [exampleComp, mul_assoc, mul_add]

private def exampleDioperad : DioperadPreLie where
  A := ExampleSpace
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  isHom := exampleHom
  isBiHom := exampleBiHom
  comp := exampleComp
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  two_torsion_free := by
    rintro ⟨a, b, c, d, e⟩ h
    change (a + a, b + b, c + c, d + d, e + e) = (0, 0, 0, 0, 0) at h
    change (a, b, c, d, e) = (0, 0, 0, 0, 0)
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  hom_zero := by
    intro p
    simp [exampleHom]
  hom_add := by
    intro p x y hx hy
    exact ⟨addSupport hx.1 hy.1, addSupport hx.2.1 hy.2.1, addSupport hx.2.2.1 hy.2.2.1,
      addSupport hx.2.2.2.1 hy.2.2.2.1, addSupport hx.2.2.2.2 hy.2.2.2.2⟩
  hom_neg := by
    intro p x hx
    simpa [exampleHom] using hx
  bihom_to_hom := by
    intro m n x hx
    exact ⟨totalDegree hx.1, totalDegree hx.2.1, totalDegree hx.2.2.1,
      totalDegree hx.2.2.2.1, totalDegree hx.2.2.2.2⟩
  comp_add_left := by
    intro x y z
    ext <;> simp [exampleComp] <;> ring
  comp_add_right := by
    intro x y z
    ext <;> simp [exampleComp] <;> ring
  comp_hom := by
    intro p q x y hx hy
    exact ⟨mulDegrees hx.1 hy.1, mulDegrees hx.1 hy.2.1, mulDegrees hx.1 hy.2.2.1,
      fun h => (h rfl).elim,
      addSupport (mulDegrees hx.1 hy.2.2.2.2) (mulDegrees hx.2.1 hy.2.2.2.1)⟩
  comp_bihom := by
    intro m n m' n' x y _ _ _ _ hx hy
    exact ⟨mulBiDegrees hx.1 hy.1, mulBiDegrees hx.1 hy.2.1, mulBiDegrees hx.1 hy.2.2.1,
      fun h => (h rfl).elim,
      addSupport (mulBiDegrees hx.1 hy.2.2.2.2) (mulBiDegrees hx.2.1 hy.2.2.2.1)⟩
  preLie := by
    intro q r x y z _ _
    rw [exampleAssoc, exampleAssoc, add_neg_cancel, add_neg_cancel]
    simp [signAct]

theorem OMA.solution : type_of% @OMA.S_mo_268891.main := by
  refine ⟨bracketSkew, bracketJacobi, ?_, ?_, ?_⟩
  · intro D alpha ha haa
    exact ⟨diffSquare D alpha ha haa, diffDeriv D alpha ha⟩
  · intro D mu delta hmu hdelta hmumu hdeltadelta hbr
    have hMu : D.isHom 1 mu := D.bihom_to_hom 2 1 mu hmu
    have hDelta : D.isHom 1 delta := D.bihom_to_hom 1 2 delta hdelta
    have hSum : D.isHom 1 (mu + delta) := D.hom_add 1 mu delta hMu hDelta
    have hSquare := compatibleSquare D mu delta hmumu hdeltadelta hbr
    refine ⟨hSquare, ?_, bracketCocycle D _ hSum, ?_⟩
    · intro p x hx
      exact ⟨diffAddL D mu delta p x,
        diffAnticommute D mu delta hMu hDelta hmumu hdeltadelta hSquare p x hx⟩
    · intro p q x y hx _ hc hd
      exact bracketCoboundary D _ hSum p q x y hx hc hd
  · refine ⟨exampleDioperad, (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0),
      (1, 0, 0, 0, 0), ?_⟩
    dsimp only [mcDiff, dioBracket, signAct, exampleDioperad, exampleBiHom]
    norm_num [exampleComp, Prod.mk.injEq]
