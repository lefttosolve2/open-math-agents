import OMAStatements.S_mo_479359

namespace OMA.S_mo_479359

private theorem multDesc_mono {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop} (hF : MultDescFilt gR gM F) :
    ∀ {p₁ p₂ n} {x : M n}, p₁ ≤ p₂ → F p₂ n x → F p₁ n x := by
  intro p₁ p₂ n x hle hx
  have hdiff : ∀ d (q : Nat), F (q + d) n x → F q n x := by
    intro d
    induction d with
    | zero =>
      intro q hq
      exact hq
    | succ d ih =>
      intro q hq
      apply ih q
      exact hF.desc (q + d) n hq
  have heq : p₁ + (p₂ - p₁) = p₂ := Nat.add_sub_of_le hle
  exact hdiff (p₂ - p₁) p₁ (heq.symm ▸ hx)

private theorem grEquiv_transport {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop}
    {m₁ m₂ : Nat} (h : m₂ = m₁) (p₁ : Nat)
    (x₁ y₁ : M m₁)
    (hmem : F p₁ m₁ (gM.ab.add x₁ (gM.ab.neg y₁))) :
    F p₁ m₂ (gM.ab.add (h ▸ x₁) (gM.ab.neg (h ▸ y₁))) := by
  cases h
  exact hmem

private theorem part1_filt
    (R M : Nat → Type) (gR : GrRing R) (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) (hF : MultDescFilt gR gM F) :
    (∀ q n x, rowFilt F q n x → rowFilt F (q + 1) n x) ∧
    (∀ q n, rowFilt F q n (gM.ab.zero n)) ∧
    (∀ q n x y, rowFilt F q n x → rowFilt F q n y → rowFilt F q n (gM.ab.add x y)) ∧
    (∀ q k n (r : R k) x, rowFilt F q n x → rowFilt F q (k + n) (gM.smul r x)) ∧
    (∀ p q (x : M (p + q)),
      (rowFilt F q (p + q) x ↔ F p (p + q) x) ∧
      (1 ≤ q → (rowFilt F (q - 1) (p + q) x ↔ F (p + 1) (p + q) x))) ∧
    (∀ k p q (r : R k) (x y : M (p + q)),
      GrEquiv gR gM F p q x y →
      GrEquiv gR gM F (k + p) q
        (Nat.add_assoc k p q ▸ gM.smul r x)
        (Nat.add_assoc k p q ▸ gM.smul r y)) ∧
    (∀ n (a : M n), RowNonTorsion gR gM F n a → ModNonTorsion gR gM n a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q n x hx
    exact multDesc_mono hF (by omega) hx
  · intro q n
    exact hF.zero_mem (n - q) n
  · intro q n x y hx hy
    exact hF.add_mem (n - q) n hx hy
  · intro q k n r x hx
    have hmul : F (k + (n - q)) (k + n) (gM.smul r x) := hF.mult k (n - q) n r hx
    exact multDesc_mono hF (by omega) hmul
  · intro p q x
    constructor
    · have hsub : (p + q) - q = p := by omega
      change F ((p + q) - q) (p + q) x ↔ F p (p + q) x
      rw [hsub]
    · intro hq
      have hsub : (p + q) - (q - 1) = p + 1 := by omega
      change F ((p + q) - (q - 1)) (p + q) x ↔ F (p + 1) (p + q) x
      rw [hsub]
  · intro k p q r x y hxy
    have hmul : F (k + (p + 1)) (k + (p + q)) (gM.smul r (gM.ab.add x (gM.ab.neg y))) :=
      hF.mult k (p + 1) (p + q) r hxy
    rw [gM.smul_add, gM.smul_neg] at hmul
    have hassoc : k + (p + 1) = (k + p) + 1 := by omega
    rw [hassoc] at hmul
    exact grEquiv_transport (Nat.add_assoc k p q) (k + p + 1) (gM.smul r x) (gM.smul r y) hmul
  · intro n a hrow k r hr hzero
    have hmem : F (k + 1) (k + n) (gM.smul r a) := by
      rw [hzero]
      exact hF.zero_mem (k + 1) (k + n)
    exact hrow k r hr hmem

private theorem part2_nonlinearity
    (R H B : Nat → Type) (gR : GrRing R) (gH : GrRing H) (gB : GrRing B)
    (piStar : ∀ {n}, R n → H n) (iStar : ∀ {n}, H n → B n)
    (hiMul : ∀ {p q} (x : H p) (y : H q), iStar (gH.mul x y) = gB.mul (iStar x) (iStar y))
    (hiPi : ∀ {k} (r : R k), 1 ≤ k → iStar (piStar r) = gB.ab.zero k) :
    (∀ {k n} (r : R k) (a : H n), 1 ≤ k →
      iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n)) ∧
    (∀ (gBMod : GrMod gR B) (k n : Nat) (r : R k) (a : H n),
      1 ≤ k → gBMod.smul r (iStar a) ≠ gB.ab.zero (k + n) →
      ¬ (∀ {k' n'} (r' : R k') (x : H n'),
          iStar (gH.mul (piStar r') x) = gBMod.smul r' (iStar x))) := by
  have hvan : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
      iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
    intro k n r a hk
    rw [hiMul, hiPi r hk, gB.zero_mul]
  refine ⟨hvan, ?_⟩
  intro gBMod k n r a hk hne hlin
  have heq : gBMod.smul r (iStar a) = gB.ab.zero (k + n) := by
    rw [← hlin r a]
    exact hvan r a hk
  exact hne heq

private theorem specSeq_proj_nonzero {R : Nat → Type} {gR : GrRing R}
    {E : Nat → Nat → Nat → Type} (S : SpecSeqData R gR E)
    (n p : Nat) (x : E 2 p n)
    (him : ∀ r p' (z : E r p' n), 2 ≤ r → S.imD r p' n z → z = (S.ab r p' n).zero 0)
    (hx : x ≠ (S.ab 2 p n).zero 0) :
    ∀ r, 2 ≤ r → S.proj r p n x ≠ (S.ab r p n).zero 0 := by
  have hstep : ∀ d, S.proj (2 + d) p n x ≠ (S.ab (2 + d) p n).zero 0 := by
    intro d
    induction d with
    | zero =>
      rw [S.proj_two]
      exact hx
    | succ d ih =>
      intro hzero
      have hiff := (S.proj_succ_zero_iff (2 + d) p n x (by omega)).mp hzero
      cases hiff with
      | inl hprev => exact ih hprev
      | inr himd => exact ih (him (2 + d) p (S.proj (2 + d) p n x) (by omega) himd)
  intro r hr
  have heq : 2 + (r - 2) = r := by omega
  rw [← heq]
  exact hstep (r - 2)

private theorem part3_positive
    (R : Nat → Type) (gR : GrRing R) (E : Nat → Nat → Nat → Type)
    (S : SpecSeqData R gR E) :
    (∀ (n : Nat) (b : E 2 0 n),
      (∀ q, n < q → ∀ p' (y : E 2 p' q), y = (S.ab 2 p' q).zero 0) →
      b ≠ (S.ab 2 0 n).zero 0 →
      ∀ (r : Nat), 2 ≤ r →
      ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
        S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0) ∧
    (∀ (n : Nat) (b : E 2 0 n),
      (∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0) →
      b ≠ (S.ab 2 0 n).zero 0 →
      ∀ (r : Nat), 2 ≤ r →
      ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
        S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0) := by
  have hcollapse :
      ∀ (n : Nat) (b : E 2 0 n),
        (∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : Nat), 2 ≤ r →
        ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
    intro n b him hb r hr k c hc
    have hcb : S.smul c b ≠ (S.ab 2 (k + 0) n).zero 0 := S.e2_free k n c b hc hb
    have hproj := specSeq_proj_nonzero S n (k + 0) (S.smul c b) him hcb r hr
    rw [S.proj_smul] at hproj
    exact hproj
  refine ⟨?_, hcollapse⟩
  intro n b htop hb r hr k c hc
  apply hcollapse n b ?_ hb r hr k c hc
  intro r' p' x hr' himx
  have hrow_r : ∀ p'' (y : E r' p'' (n + r' - 1)), y = (S.ab r' p'' (n + r' - 1)).zero 0 :=
    S.row_zero_prop r' (n + r' - 1) hr' (htop (n + r' - 1) (by omega))
  exact S.imD_vanish_of_row_zero r' p' n x hr' hrow_r himx

private theorem borelCochain_transport_eq {m₁ m₂ : Nat} (h : m₁ = m₂)
    (a : BorelCochain m₁) (b : BorelCochain m₂)
    (hc0 : a.c0 = b.c0) (hc2 : a.c2 = b.c2) (hc3 : a.c3 = b.c3) :
    a = h.symm ▸ b := by
  cases h
  cases a
  cases b
  dsimp at hc0 hc2 hc3
  subst hc0
  subst hc2
  subst hc3
  rfl

private theorem part4_counterexample :
    polyGenT ≠ polyTRing.ab.zero 2 ∧
    (∀ n (x : BorelCochain n), borelD (n + 1) (borelD n x) = borelAb.zero (n + 2)) ∧
    (∀ k n (r : PolyT k) (x : BorelCochain n),
      borelD (k + n) (borelMod.smul r x) =
        (Nat.add_assoc k n 1).symm ▸ borelMod.smul r (borelD n x)) ∧
    (∀ n (r : PolyT n), borelD n (borelPi n r) = borelAb.zero (n + 1)) ∧
    (∀ n (r : PolyT n), r ≠ polyTRing.ab.zero n → ¬ IsBorelCoboundary n (borelPi n r)) ∧
    (borelD 2 borelClassA = borelAb.zero 3 ∧
      borelFiberI2 borelClassA = 1 ∧
      ¬ IsBorelCoboundary 2 borelClassA) ∧
    IsBorelCoboundary 4 (borelMod.smul polyGenT borelClassA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hval : (1 : Int) = 0 := congrArg PolyT.val h
    exact absurd hval (by decide)
  · intro n x
    rfl
  · intro k n r x
    exact borelCochain_transport_eq (Nat.add_assoc k n 1)
      (borelD (k + n) (borelMod.smul r x))
      (borelMod.smul r (borelD n x))
      (Int.mul_zero r.val).symm
      rfl
      (Int.mul_zero r.val).symm
  · intro n r
    rfl
  · intro n r hr hcb
    cases n with
    | zero =>
      exact hcb
    | succ m =>
      rcases hcb with ⟨y, hy⟩
      have hval : r.val = 0 := (congrArg BorelCochain.c0 hy).symm
      apply hr
      cases r
      dsimp at hval
      subst hval
      rfl
  · refine ⟨rfl, rfl, ?_⟩
    rintro ⟨y, hy⟩
    have hc3 : y.c3 = 1 := congrArg BorelCochain.c2 hy
    have hz : y.c3 = 0 := y.hc3 (Or.inr (by decide))
    rw [hz] at hc3
    exact absurd hc3 (by decide)
  · exact ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩

end OMA.S_mo_479359

theorem OMA.solution : type_of% @OMA.S_mo_479359.main :=
  ⟨OMA.S_mo_479359.part1_filt, OMA.S_mo_479359.part2_nonlinearity,
   OMA.S_mo_479359.part3_positive, OMA.S_mo_479359.part4_counterexample⟩
