import OMAStatements.S_mo_307095

open OMA.S_mo_307095

-- ============================================================
-- Section 1: AbGroup & CochainComplex helper lemmas
-- ============================================================

private theorem ab_add_right_neg {G : Type} (AG : AbGroup G) (a : G) :
    AG.add a (AG.neg a) = AG.zero := by
  rw [AG.add_comm, AG.add_left_neg]

private theorem ab_add_right_cancel {G : Type} (AG : AbGroup G) {a b c : G}
    (h : AG.add a c = AG.add b c) : a = b := by
  have h1 := congrArg (fun x => AG.add x (AG.neg c)) h
  simp only [AG.add_assoc, ab_add_right_neg AG, AG.add_zero] at h1
  exact h1

private theorem ab_map_neg {G H : Type} {AG : AbGroup G} {AH : AbGroup H}
    (f : AbHom AG AH) (a : G) : f.toFun (AG.neg a) = AH.neg (f.toFun a) := by
  apply ab_add_right_cancel AH (c := f.toFun a)
  rw [← f.map_add, AG.add_left_neg, f.map_zero, AH.add_left_neg]

private theorem transport_zero {X : CochainComplex} {m n : Int} (h : m = n) :
    (h ▸ (X.ab m).zero) = (X.ab n).zero := by
  cases h; rfl

private theorem transport_map {X Y : CochainComplex} (f : ChainMap X Y)
    {m n : Int} (h : m = n) (x : X.obj m) :
    (f.f n).toFun (h ▸ x) = h ▸ (f.f m).toFun x := by
  cases h; rfl

private theorem transport_d_eq {X : CochainComplex} {m n : Int}
    (h : m = n) (h1 : m + 1 = n + 1) (x : X.obj m) :
    (X.d n).toFun (h ▸ x) = h1 ▸ (X.d m).toFun x := by
  cases h; rfl

private theorem transport_d_sq {X : CochainComplex} {m n : Int}
    (h : m + 1 = n) (x : X.obj m) :
    (X.d n).toFun (h ▸ (X.d m).toFun x) = (X.ab (n + 1)).zero := by
  cases h; exact X.d_sq m x

private theorem transport_eq_iff {X : CochainComplex} {m n : Int}
    (h : m = n) {x y : X.obj m} (heq : h ▸ x = h ▸ y) : x = y := by
  cases h; exact heq

private theorem cohom_sub_zero {X : CochainComplex} {n : Int} {x : X.obj n}
    (h : (X.ab n).add x ((X.ab n).neg x) = (X.ab n).zero) :
    IsCoboundary X n ((X.ab n).add x ((X.ab n).neg x)) := by
  rw [h]
  refine ⟨(X.ab (n - 1)).zero, ?_⟩
  rw [(X.d (n - 1)).map_zero]
  exact transport_zero (Int.sub_add_cancel n 1)

-- ============================================================
-- Section 2: Part 1 (Connecting-map / Vanishing-obstruction criterion)
-- ============================================================

private theorem h_surj_of_vanishesK (K A I : CochainComplex)
    (u : ChainMap K A) (p : ChainMap A I) (n : Int)
    (hses : IsShortExact K A I u p) (hK : VanishesH K (n + 1)) :
    HSurjective A I p n := by
  intro y hy
  rcases (hses n).2.1 y with ⟨a, ha⟩
  have hpda : (p.f (n + 1)).toFun ((A.d n).toFun a) = (I.ab (n + 1)).zero := by
    rw [p.comm n a, ha]
    exact hy
  rcases ((hses (n + 1)).2.2 ((A.d n).toFun a)).mp hpda with ⟨k, hk⟩
  have hk_cyc : IsCocycle K (n + 1) k := by
    apply (hses ((n + 1) + 1)).1
    rw [u.comm (n + 1) k, hk, A.d_sq n a, (u.f ((n + 1) + 1)).map_zero]
  rcases hK k hk_cyc with ⟨k0, hk0⟩
  have hsub : (n + 1) - 1 = n := by omega
  let k0' : K.obj n := hsub ▸ k0
  have hk0' : (K.d n).toFun k0' = k := by
    dsimp only [k0']
    rw [transport_d_eq hsub (Int.sub_add_cancel (n + 1) 1) k0]
    exact hk0
  let a' : A.obj n := (A.ab n).add a ((A.ab n).neg ((u.f n).toFun k0'))
  refine ⟨a', ?_, ?_⟩
  · unfold IsCocycle
    dsimp only [a']
    rw [(A.d n).map_add, ab_map_neg (A.d n), ← u.comm n k0', hk0', ← hk, ab_add_right_neg (A.ab (n + 1))]
  · unfold CohomEq
    dsimp only [a']
    have hpu : (p.f n).toFun ((u.f n).toFun k0') = (I.ab n).zero :=
      ((hses n).2.2 ((u.f n).toFun k0')).mpr ⟨k0', rfl⟩
    rw [(p.f n).map_add, ab_map_neg (p.f n), ha, hpu]
    have hneg0 : (I.ab n).neg (I.ab n).zero = (I.ab n).zero := by
      apply ab_add_right_cancel (I.ab n) (c := (I.ab n).zero)
      rw [(I.ab n).add_left_neg, (I.ab n).add_zero]
    rw [hneg0, (I.ab n).add_zero]
    exact cohom_sub_zero (ab_add_right_neg (I.ab n) y)

private theorem h_inj_of_vanishesC (I B C : CochainComplex)
    (q : ChainMap I B) (v : ChainMap B C) (n : Int)
    (hses : IsShortExact I B C q v) (hC : VanishesH C (n - 1)) :
    HInjective I B q n := by
  intro x _ hx_bdry
  rcases hx_bdry with ⟨b, hb⟩
  have hvb_cyc : IsCocycle C (n - 1) ((v.f (n - 1)).toFun b) := by
    unfold IsCocycle
    rw [← v.comm (n - 1) b]
    apply transport_eq_iff (Int.sub_add_cancel n 1)
    rw [← transport_map v (Int.sub_add_cancel n 1) ((B.d (n - 1)).toFun b), hb, transport_zero (Int.sub_add_cancel n 1)]
    exact ((hses n).2.2 ((q.f n).toFun x)).mpr ⟨x, rfl⟩
  rcases hC ((v.f (n - 1)).toFun b) hvb_cyc with ⟨c0, hc0⟩
  rcases (hses ((n - 1) - 1)).2.1 c0 with ⟨b0, hb0⟩
  let db0 : B.obj (n - 1) := (Int.sub_add_cancel (n - 1) 1) ▸ (B.d ((n - 1) - 1)).toFun b0
  have hvdb0 : (v.f (n - 1)).toFun db0 = (v.f (n - 1)).toFun b := by
    dsimp only [db0]
    rw [transport_map v (Int.sub_add_cancel (n - 1) 1), v.comm ((n - 1) - 1) b0, hb0, hc0]
  let b' : B.obj (n - 1) := (B.ab (n - 1)).add b ((B.ab (n - 1)).neg db0)
  have hvb' : (v.f (n - 1)).toFun b' = (C.ab (n - 1)).zero := by
    dsimp only [b']
    rw [(v.f (n - 1)).map_add, ab_map_neg (v.f (n - 1)), hvdb0, ab_add_right_neg (C.ab (n - 1))]
  rcases ((hses (n - 1)).2.2 b').mp hvb' with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hdb0_sq : (B.d (n - 1)).toFun db0 = (B.ab ((n - 1) + 1)).zero := by
    dsimp only [db0]
    exact transport_d_sq (Int.sub_add_cancel (n - 1) 1) b0
  have hdb' : (B.d (n - 1)).toFun b' = (B.d (n - 1)).toFun b := by
    dsimp only [b']
    rw [(B.d (n - 1)).map_add, ab_map_neg (B.d (n - 1)), hdb0_sq]
    have hneg0 : (B.ab ((n - 1) + 1)).neg (B.ab ((n - 1) + 1)).zero = (B.ab ((n - 1) + 1)).zero := by
      apply ab_add_right_cancel (B.ab ((n - 1) + 1)) (c := (B.ab ((n - 1) + 1)).zero)
      rw [(B.ab ((n - 1) + 1)).add_left_neg, (B.ab ((n - 1) + 1)).add_zero]
    rw [hneg0, (B.ab ((n - 1) + 1)).add_zero]
  have hqy : (q.f ((n - 1) + 1)).toFun ((I.d (n - 1)).toFun y) = (B.d (n - 1)).toFun b := by
    rw [q.comm (n - 1) y, hy, hdb']
  apply (hses n).1
  rw [transport_map q (Int.sub_add_cancel n 1) ((I.d (n - 1)).toFun y), hqy, hb]

private theorem part1_criterion :
    forall (K A I B C : CochainComplex)
        (u : ChainMap K A) (p : ChainMap A I) (q : ChainMap I B) (v : ChainMap B C) (n : Int),
      IsShortExact K A I u p ->
      IsShortExact I B C q v ->
      (VanishesH K (n + 1) -> HSurjective A I p n) /\
      (VanishesH C (n - 1) -> HInjective I B q n) /\
      (VanishesH K (n + 1) -> VanishesH C (n - 1) -> HImageMatches A I B p q n) := by
  intro K A I B C u p q v n h1 h2
  refine ⟨h_surj_of_vanishesK K A I u p n h1, h_inj_of_vanishesC I B C q v n h2, ?_⟩
  intro hK hC
  refine ⟨?_, h_inj_of_vanishesC I B C q v n h2 hC⟩
  intro y hy
  rcases h_surj_of_vanishesK K A I u p n h1 hK y hy with ⟨a, ha_cyc, hcohom⟩
  refine ⟨a, ha_cyc, ?_⟩
  rcases hcohom with ⟨z, hz⟩
  refine ⟨(q.f (n - 1)).toFun z, ?_⟩
  rw [← q.comm (n - 1) z, ← transport_map q (Int.sub_add_cancel n 1) ((I.d (n - 1)).toFun z), hz]
  rw [(q.f n).map_add, ab_map_neg (q.f n)]

-- ============================================================
-- Section 3: Part 2 (Concrete projective P^1 -> pt counterexample)
-- ============================================================

private def p1U_fun (n : Int) : p1K.obj n -> p1A.obj n :=
  if h : n = 0 then
    fun x => by subst h; exact x
  else
    fun _ => (p1A.ab n).zero

private def p1U : ChainMap p1K p1A where
  f n := {
    toFun := p1U_fun n
    map_add := fun a b => by
      unfold p1U_fun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1A.ab n).zero_add _).symm
    map_zero := by
      unfold p1U_fun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n x := by
    unfold p1U_fun p1K p1A p1A_dFun
    dsimp only
    by_cases h : n = 0
    · subst h
      have h1 : ¬ ((0 : Int) + 1 = 0) := by decide
      have h2 : ¬ ((0 : Int) = -1) := by decide
      simp only [h1, h2, ↓reduceDIte]
    · by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn
        rfl
      · simp only [h, h1, ↓reduceDIte]
        by_cases h2 : n = -1
        · subst h2; rfl
        · simp only [h2, ↓reduceDIte]

private def p1P_fun (n : Int) : p1A.obj n -> p1I.obj n :=
  if h : n = -1 then
    fun x => by subst h; exact x
  else if h1 : n = 1 then
    fun x => by subst h1; exact x
  else
    fun _ => (p1I.ab n).zero

private def p1P : ChainMap p1A p1I where
  f n := {
    toFun := p1P_fun n
    map_add := fun a b => by
      unfold p1P_fun
      by_cases h : n = -1
      · subst h; rfl
      · by_cases h1 : n = 1
        · subst h1; rfl
        · simp only [h, h1, ↓reduceDIte]
          exact ((p1I.ab n).zero_add _).symm
    map_zero := by
      unfold p1P_fun
      by_cases h : n = -1
      · subst h; rfl
      · by_cases h1 : n = 1
        · subst h1; rfl
        · simp only [h, h1, ↓reduceDIte]
  }
  comm n x := by
    unfold p1P_fun p1I p1A p1A_dFun
    dsimp only
    by_cases h1 : n + 1 = -1
    · have hn : n = -2 := by omega
      subst hn; rfl
    · by_cases h2 : n + 1 = 1
      · have hn : n = 0 := by omega
        subst hn; rfl
      · simp only [h1, h2, ↓reduceDIte]

private def p1Q_fun (n : Int) : p1I.obj n -> p1B.obj n :=
  if h : n = -1 then
    fun x => by subst h; exact x
  else if h1 : n = 1 then
    fun x => by subst h1; exact x
  else
    fun _ => (p1B.ab n).zero

private def p1Q : ChainMap p1I p1B where
  f n := {
    toFun := p1Q_fun n
    map_add := fun a b => by
      unfold p1Q_fun
      by_cases h : n = -1
      · subst h; rfl
      · by_cases h1 : n = 1
        · subst h1; rfl
        · simp only [h, h1, ↓reduceDIte]
          exact ((p1B.ab n).zero_add _).symm
    map_zero := by
      unfold p1Q_fun
      by_cases h : n = -1
      · subst h; rfl
      · by_cases h1 : n = 1
        · subst h1; rfl
        · simp only [h, h1, ↓reduceDIte]
  }
  comm n x := by
    unfold p1Q_fun p1I p1B p1B_dFun
    dsimp only
    by_cases h : n = 0
    · subst h; rfl
    · simp only [h, ↓reduceDIte]
      by_cases h1 : n + 1 = -1
      · have hn : n = -2 := by omega
        subst hn; rfl
      · by_cases h2 : n + 1 = 1
        · have hn : n = 0 := by omega
          exact absurd hn h
        · simp only [h1, h2, ↓reduceDIte]

private def p1V_fun (n : Int) : p1B.obj n -> p1K.obj n :=
  if h : n = 0 then
    fun x => by subst h; exact x
  else
    fun _ => (p1K.ab n).zero

private def p1V : ChainMap p1B p1K where
  f n := {
    toFun := p1V_fun n
    map_add := fun a b => by
      unfold p1V_fun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1K.ab n).zero_add _).symm
    map_zero := by
      unfold p1V_fun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n x := by
    unfold p1V_fun p1K p1B p1B_dFun
    dsimp only
    by_cases h : n + 1 = 0
    · have hn : n = -1 := by omega
      subst hn; rfl
    · simp only [h, ↓reduceDIte]

private theorem p1Obj_subsingleton (active : Int -> Bool) (k : Int) (h : active k = false)
    (x y : p1Obj active k) : x = y := by
  revert x y
  unfold p1Obj
  rw [h]
  change ∀ x y : Unit, x = y
  intro x y
  cases x; cases y; rfl

private theorem p1_ses1 : IsShortExact p1K p1A p1I p1U p1P := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    unfold p1U p1U_fun at hxy
    dsimp only at hxy
    by_cases h : n = 0
    · subst h; exact hxy
    · have hne : (n == 0) = false := by
        cases h0 : (n == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h0) h
      exact p1Obj_subsingleton (fun m => m == 0) n hne x y
  · intro z
    by_cases h : n = -1
    · subst h; exact ⟨z, rfl⟩
    · by_cases h1 : n = 1
      · subst h1; exact ⟨z, rfl⟩
      · refine ⟨(p1A.ab n).zero, ?_⟩
        have hne : (n == -1 || n == 1) = false := by
          cases hm : (n == -1)
          · cases hp : (n == 1)
            · rfl
            · exact absurd (beq_iff_eq.mp hp) h1
          · exact absurd (beq_iff_eq.mp hm) h
        exact p1Obj_subsingleton (fun m => m == -1 || m == 1) n hne _ z
  · intro a
    by_cases h : n = 0
    · subst h
      constructor
      · intro _; exact ⟨a, rfl⟩
      · intro _; rfl
    · by_cases hm : n = -1
      · subst hm
        constructor
        · intro ha; exact ⟨(), ha.symm⟩
        · rintro ⟨_, hk⟩; exact hk.symm
      · by_cases hp : n = 1
        · subst hp
          constructor
          · intro ha; exact ⟨(), ha.symm⟩
          · rintro ⟨_, hk⟩; exact hk.symm
        · constructor
          · intro _
            refine ⟨(p1K.ab n).zero, ?_⟩
            have hne : (n == -1 || n == 0 || n == 1) = false := by
              cases c1 : (n == -1)
              · cases c2 : (n == 0)
                · cases c3 : (n == 1)
                  · rfl
                  · exact absurd (beq_iff_eq.mp c3) hp
                · exact absurd (beq_iff_eq.mp c2) h
              · exact absurd (beq_iff_eq.mp c1) hm
            exact p1Obj_subsingleton (fun m => m == -1 || m == 0 || m == 1) n hne _ a
          · intro _
            unfold p1P p1P_fun
            dsimp only
            simp only [hm, hp, ↓reduceDIte]

private theorem p1_ses2 : IsShortExact p1I p1B p1K p1Q p1V := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    unfold p1Q p1Q_fun at hxy
    dsimp only at hxy
    by_cases hm : n = -1
    · subst hm; exact hxy
    · by_cases hp : n = 1
      · subst hp; exact hxy
      · have hne : (n == -1 || n == 1) = false := by
          cases c1 : (n == -1)
          · cases c2 : (n == 1)
            · rfl
            · exact absurd (beq_iff_eq.mp c2) hp
          · exact absurd (beq_iff_eq.mp c1) hm
        exact p1Obj_subsingleton (fun m => m == -1 || m == 1) n hne x y
  · intro z
    by_cases h : n = 0
    · subst h; exact ⟨z, rfl⟩
    · refine ⟨(p1B.ab n).zero, ?_⟩
      have hne : (n == 0) = false := by
        cases c1 : (n == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp c1) h
      exact p1Obj_subsingleton (fun m => m == 0) n hne _ z
  · intro b
    by_cases hm : n = -1
    · subst hm
      constructor
      · intro _; exact ⟨b, rfl⟩
      · intro _; rfl
    · by_cases hp : n = 1
      · subst hp
        constructor
        · intro _; exact ⟨b, rfl⟩
        · intro _; rfl
      · by_cases h0 : n = 0
        · subst h0
          constructor
          · intro hb; exact ⟨(), hb.symm⟩
          · rintro ⟨_, hk⟩; exact hk.symm
        · constructor
          · intro _
            refine ⟨(p1I.ab n).zero, ?_⟩
            have hne : (n == -1 || n == 0 || n == 1) = false := by
              cases c1 : (n == -1)
              · cases c2 : (n == 0)
                · cases c3 : (n == 1)
                  · rfl
                  · exact absurd (beq_iff_eq.mp c3) hp
                · exact absurd (beq_iff_eq.mp c2) h0
              · exact absurd (beq_iff_eq.mp c1) hm
            exact p1Obj_subsingleton (fun m => m == -1 || m == 0 || m == 1) n hne _ b
          · intro _
            unfold p1V p1V_fun
            dsimp only
            simp only [h0, ↓reduceDIte]

private theorem part2_p1_counterexample :
    exists (u : ChainMap p1K p1A) (p : ChainMap p1A p1I)
           (q : ChainMap p1I p1B) (v : ChainMap p1B p1K),
      IsShortExact p1K p1A p1I u p /\
      IsShortExact p1I p1B p1K q v /\
      VanishesH p1A (-1) /\ NonzeroH p1I (-1) /\ ¬ HImageMatches p1A p1I p1B p q (-1) /\
      VanishesH p1B 1 /\ NonzeroH p1I 1 /\ ¬ HImageMatches p1A p1I p1B p q 1 := by
  refine ⟨p1U, p1P, p1Q, p1V, p1_ses1, p1_ses2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- VanishesH p1A (-1): d^{-1} = id on Z, so cocycle => x = 0 => coboundary
    intro x hx
    unfold IsCocycle p1A p1A_dFun at hx
    dsimp only at hx
    refine ⟨(), ?_⟩
    exact hx.symm
  · -- NonzeroH p1I (-1): 1 in Z is a cocycle and not a coboundary (d^{-2} = 0)
    refine ⟨(1 : Int), rfl, ?_⟩
    rintro ⟨y, hy⟩
    change (0 : Int) = 1 at hy
    omega
  · -- ¬ HImageMatches p1A p1I p1B p1P p1Q (-1): H^{-1}(A) = 0 so Im = 0, while q(1) = 1 != 0 in H^{-1}(B)
    rintro ⟨hsurj, _⟩
    rcases hsurj (1 : Int) rfl with ⟨a, ha_cyc, y, hy⟩
    change Int at a
    change a = (0 : Int) at ha_cyc
    change (0 : Int) = a + -(1 : Int) at hy
    rw [ha_cyc] at hy
    omega
  · -- VanishesH p1B 1: d^0 = id on Z, so every x in Z is d^0(x)
    intro x _
    exact ⟨x, rfl⟩
  · -- NonzeroH p1I 1: 1 in Z is a cocycle and not a coboundary (d^0 = 0 on I)
    refine ⟨(1 : Int), rfl, ?_⟩
    rintro ⟨y, hy⟩
    change (0 : Int) = 1 at hy
    omega
  · -- ¬ HImageMatches p1A p1I p1B p1P p1Q 1: q is not injective on H^1 since H^1(B) = 0
    rintro ⟨_, hinj⟩
    have hbd : IsCoboundary p1I 1 (1 : Int) := hinj (1 : Int) rfl ⟨(1 : Int), rfl⟩
    rcases hbd with ⟨y, hy⟩
    change (0 : Int) = 1 at hy
    omega

-- ============================================================
-- Section 4: Part 3 (Failure even when A and B are concentrated in deg 0!)
-- ============================================================

-- K = Z in deg 1, I = Z in deg 0, C = Z in deg -1
-- A = (Z in deg 0 --id--> Z in deg 1), B = (Z in deg -1 --id--> Z in deg 0)
private def c3K : CochainComplex where
  obj := p1Obj (fun n => n == 1)
  ab := p1Ab (fun n => n == 1)
  d n := {
    toFun := fun _ => (p1Ab (fun k => k == 1) (n + 1)).zero
    map_add := fun _ _ => ((p1Ab (fun k => k == 1) (n + 1)).zero_add _).symm
    map_zero := rfl
  }
  d_sq _ _ := rfl

private def c3I : CochainComplex where
  obj := p1Obj (fun n => n == 0)
  ab := p1Ab (fun n => n == 0)
  d n := {
    toFun := fun _ => (p1Ab (fun k => k == 0) (n + 1)).zero
    map_add := fun _ _ => ((p1Ab (fun k => k == 0) (n + 1)).zero_add _).symm
    map_zero := rfl
  }
  d_sq _ _ := rfl

private def c3C : CochainComplex where
  obj := p1Obj (fun n => n == -1)
  ab := p1Ab (fun n => n == -1)
  d n := {
    toFun := fun _ => (p1Ab (fun k => k == -1) (n + 1)).zero
    map_add := fun _ _ => ((p1Ab (fun k => k == -1) (n + 1)).zero_add _).symm
    map_zero := rfl
  }
  d_sq _ _ := rfl

private def c3A_dFun (n : Int) : p1Obj (fun k => k == 0 || k == 1) n ->
    p1Obj (fun k => k == 0 || k == 1) (n + 1) :=
  if h : n = 0 then
    fun x => by subst h; exact x
  else
    fun _ => (p1Ab (fun k => k == 0 || k == 1) (n + 1)).zero

private def c3A : CochainComplex where
  obj := p1Obj (fun k => k == 0 || k == 1)
  ab := p1Ab (fun k => k == 0 || k == 1)
  d n := {
    toFun := c3A_dFun n
    map_add := fun _ _ => by
      unfold c3A_dFun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1Ab (fun k => k == 0 || k == 1) (n + 1)).zero_add _).symm
    map_zero := by
      unfold c3A_dFun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  d_sq n _ := by
    unfold c3A_dFun
    by_cases h : n = 0
    · subst h
      have h1 : ¬ ((0 : Int) + 1 = 0) := by decide
      simp only [h1, ↓reduceDIte]
    · by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn; rfl
      · simp only [h1, ↓reduceDIte]

private def c3B_dFun (n : Int) : p1Obj (fun k => k == -1 || k == 0) n ->
    p1Obj (fun k => k == -1 || k == 0) (n + 1) :=
  if h : n = -1 then
    fun x => by subst h; exact x
  else
    fun _ => (p1Ab (fun k => k == -1 || k == 0) (n + 1)).zero

private def c3B : CochainComplex where
  obj := p1Obj (fun k => k == -1 || k == 0)
  ab := p1Ab (fun k => k == -1 || k == 0)
  d n := {
    toFun := c3B_dFun n
    map_add := fun _ _ => by
      unfold c3B_dFun
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1Ab (fun k => k == -1 || k == 0) (n + 1)).zero_add _).symm
    map_zero := by
      unfold c3B_dFun
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  d_sq n _ := by
    unfold c3B_dFun
    by_cases h : n = -1
    · subst h
      have h1 : ¬ ((-1 : Int) + 1 = -1) := by decide
      simp only [h1, ↓reduceDIte]
    · by_cases h1 : n + 1 = -1
      · have hn : n = -2 := by omega
        subst hn; rfl
      · simp only [h1, ↓reduceDIte]

private def c3U : ChainMap c3K c3A where
  f n := {
    toFun := if h : n = 1 then fun x => by subst h; exact x else fun _ => (c3A.ab n).zero
    map_add := fun _ _ => by
      by_cases h : n = 1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]; exact ((c3A.ab n).zero_add _).symm
    map_zero := by
      by_cases h : n = 1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n _ := by
    unfold c3K c3A c3A_dFun
    dsimp only
    by_cases h : n = 1
    · subst h
      have h1 : ¬ ((1 : Int) + 1 = 1) := by decide
      have h2 : ¬ ((1 : Int) = 0) := by decide
      simp only [h1, h2, ↓reduceDIte]
    · by_cases h1 : n + 1 = 1
      · have hn : n = 0 := by omega
        subst hn; rfl
      · simp only [h, h1, ↓reduceDIte]
        by_cases h2 : n = 0
        · subst h2; rfl
        · simp only [h2, ↓reduceDIte]

private def c3P : ChainMap c3A c3I where
  f n := {
    toFun := if h : n = 0 then fun x => by subst h; exact x else fun _ => (c3I.ab n).zero
    map_add := fun _ _ => by
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]; exact ((c3I.ab n).zero_add _).symm
    map_zero := by
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n _ := by
    unfold c3A c3I c3A_dFun
    dsimp only
    by_cases h : n + 1 = 0
    · have hn : n = -1 := by omega
      subst hn; rfl
    · simp only [h, ↓reduceDIte]

private def c3Q : ChainMap c3I c3B where
  f n := {
    toFun := if h : n = 0 then fun x => by subst h; exact x else fun _ => (c3B.ab n).zero
    map_add := fun _ _ => by
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]; exact ((c3B.ab n).zero_add _).symm
    map_zero := by
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n _ := by
    unfold c3I c3B c3B_dFun
    dsimp only
    by_cases h : n = -1
    · subst h; rfl
    · simp only [h, ↓reduceDIte]
      by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        exact absurd hn h
      · simp only [h1, ↓reduceDIte]

private def c3V : ChainMap c3B c3C where
  f n := {
    toFun := if h : n = -1 then fun x => by subst h; exact x else fun _ => (c3C.ab n).zero
    map_add := fun _ _ => by
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]; exact ((c3C.ab n).zero_add _).symm
    map_zero := by
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  comm n _ := by
    unfold c3B c3C c3B_dFun
    dsimp only
    by_cases h : n + 1 = -1
    · have hn : n = -2 := by omega
      subst hn; rfl
    · simp only [h, ↓reduceDIte]

private theorem part3_deg0_counterexample :
    exists (K A I B C : CochainComplex)
           (u : ChainMap K A) (p : ChainMap A I) (q : ChainMap I B) (v : ChainMap B C),
      IsShortExact K A I u p /\
      IsShortExact I B C q v /\
      (forall k, k ≠ 0 -> VanishesH A k) /\
      (forall k, k ≠ 0 -> VanishesH B k) /\
      NonzeroH I 0 /\
      ¬ HImageMatches A I B p q 0 := by
  refine ⟨c3K, c3A, c3I, c3B, c3C, c3U, c3P, c3Q, c3V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsShortExact c3K c3A c3I c3U c3P
    intro n
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold c3U at hxy; dsimp only at hxy
      by_cases h : n = 1
      · subst h; exact hxy
      · have hne : (n == 1) = false := by
          cases c1 : (n == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp c1) h
        exact p1Obj_subsingleton (fun m => m == 1) n hne x y
    · intro z
      by_cases h : n = 0
      · subst h; exact ⟨z, rfl⟩
      · refine ⟨(c3A.ab n).zero, ?_⟩
        have hne : (n == 0) = false := by
          cases c1 : (n == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp c1) h
        exact p1Obj_subsingleton (fun m => m == 0) n hne _ z
    · intro a
      by_cases h1 : n = 1
      · subst h1; exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
      · by_cases h0 : n = 0
        · subst h0
          exact ⟨fun ha => ⟨(), ha.symm⟩, fun ⟨_, hk⟩ => hk.symm⟩
        · constructor
          · intro _
            refine ⟨(c3K.ab n).zero, ?_⟩
            have hne : (n == 0 || n == 1) = false := by
              cases c1 : (n == 0)
              · cases c2 : (n == 1)
                · rfl
                · exact absurd (beq_iff_eq.mp c2) h1
              · exact absurd (beq_iff_eq.mp c1) h0
            exact p1Obj_subsingleton (fun m => m == 0 || m == 1) n hne _ a
          · intro _; unfold c3P; dsimp only; simp only [h0, ↓reduceDIte]
  · -- IsShortExact c3I c3B c3C c3Q c3V
    intro n
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold c3Q at hxy; dsimp only at hxy
      by_cases h : n = 0
      · subst h; exact hxy
      · have hne : (n == 0) = false := by
          cases c1 : (n == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp c1) h
        exact p1Obj_subsingleton (fun m => m == 0) n hne x y
    · intro z
      by_cases h : n = -1
      · subst h; exact ⟨z, rfl⟩
      · refine ⟨(c3B.ab n).zero, ?_⟩
        have hne : (n == -1) = false := by
          cases c1 : (n == -1)
          · rfl
          · exact absurd (beq_iff_eq.mp c1) h
        exact p1Obj_subsingleton (fun m => m == -1) n hne _ z
    · intro b
      by_cases h0 : n = 0
      · subst h0; exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      · by_cases hm : n = -1
        · subst hm
          exact ⟨fun hb => ⟨(), hb.symm⟩, fun ⟨_, hk⟩ => hk.symm⟩
        · constructor
          · intro _
            refine ⟨(c3I.ab n).zero, ?_⟩
            have hne : (n == -1 || n == 0) = false := by
              cases c1 : (n == -1)
              · cases c2 : (n == 0)
                · rfl
                · exact absurd (beq_iff_eq.mp c2) h0
              · exact absurd (beq_iff_eq.mp c1) hm
            exact p1Obj_subsingleton (fun m => m == -1 || m == 0) n hne _ b
          · intro _; unfold c3V; dsimp only; simp only [hm, ↓reduceDIte]
  · -- forall k != 0, VanishesH c3A k
    intro k hk x _
    by_cases h1 : k = 1
    · subst h1; exact ⟨x, rfl⟩
    · refine ⟨(c3A.ab (k - 1)).zero, ?_⟩
      have hne : (k == 0 || k == 1) = false := by
        cases c1 : (k == 0)
        · cases c2 : (k == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp c2) h1
        · exact absurd (beq_iff_eq.mp c1) hk
      exact p1Obj_subsingleton (fun m => m == 0 || m == 1) k hne _ x
  · -- forall k != 0, VanishesH c3B k
    intro k hk x hx
    by_cases hm : k = -1
    · subst hm
      unfold IsCocycle c3B c3B_dFun at hx; dsimp only at hx
      exact ⟨(), hx.symm⟩
    · refine ⟨(c3B.ab (k - 1)).zero, ?_⟩
      have hne : (k == -1 || k == 0) = false := by
        cases c1 : (k == -1)
        · cases c2 : (k == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp c2) hk
        · exact absurd (beq_iff_eq.mp c1) hm
      exact p1Obj_subsingleton (fun m => m == -1 || m == 0) k hne _ x
  · -- NonzeroH c3I 0
    refine ⟨(1 : Int), rfl, ?_⟩
    rintro ⟨_, hy⟩
    change (0 : Int) = 1 at hy
    omega
  · -- ¬ HImageMatches c3A c3I c3B c3P c3Q 0
    rintro ⟨_, hinj⟩
    have hbd : IsCoboundary c3I 0 (1 : Int) := hinj (1 : Int) rfl ⟨(1 : Int), rfl⟩
    rcases hbd with ⟨_, hy⟩
    change (0 : Int) = 1 at hy
    omega

theorem OMA.solution : type_of% @OMA.S_mo_307095.main :=
  ⟨part1_criterion, part2_p1_counterexample, part3_deg0_counterexample⟩
