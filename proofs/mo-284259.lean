import OMAStatements.S_mo_284259

open OMA.S_mo_284259

/-! ### Section 1: Sign arithmetic, `sumFin`, and finite decidability helpers -/

private lemma signMul_comm (a b : Bool) : signMul a b = signMul b a := by
  cases a <;> cases b <;> rfl

private lemma signMul_assoc (a b c : Bool) :
    signMul (signMul a b) c = signMul a (signMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma signMul_self (a : Bool) : signMul a a = true := by
  cases a <;> rfl

private lemma signMul_true_left (a : Bool) : signMul true a = a := by
  cases a <;> rfl

private lemma signMul_true_right (a : Bool) : signMul a true = a := by
  cases a <;> rfl

private lemma signVal_mul {K : Type*} [CommRing K] (a b : Bool) :
    signVal (K := K) (signMul a b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signMul, signVal]

private lemma signVal_sq {K : Type*} [CommRing K] (a : Bool) :
    signVal (K := K) a * signVal a = 1 := by
  cases a <;> simp [signVal]

private lemma signVal_not {K : Type*} [CommRing K] (a : Bool) :
    signVal (K := K) (!a) = -signVal a := by
  cases a <;> simp [signVal]

private lemma sumFin_zero {K : Type*} [AddCommMonoid K] (n : Nat) :
    sumFin (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, add_zero]

private lemma sumFin_congr {K : Type*} [AddCommMonoid K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma sumFin_add {K : Type*} [AddCommMonoid K] {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ac_rfl

private lemma sumFin_mul_left {K : Type*} [CommRing K] {n : Nat} (c : K) (f : Fin n → K) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), mul_add]

private lemma sumFin_mul_right {K : Type*} [CommRing K] {n : Nat} (f : Fin n → K) (c : K) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), add_mul]

private lemma sumFin_single {K : Type*} [CommRing K] {n : Nat} (k : Fin n) (v : K) :
    sumFin (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hzero : sumFin (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [sumFin_congr (g := fun _ : Fin n => (0 : K))]
        · exact sumFin_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      rw [hzero, zero_add]
      simp
    · have hne : Fin.last n ≠ k'.castSucc := fun h =>
        Nat.ne_of_lt k'.isLt (congrArg Fin.val h).symm
      have hcast : sumFin (fun i : Fin n => if i.castSucc = k'.castSucc then v else 0) =
          sumFin (fun i : Fin n => if i = k' then v else 0) := by
        refine sumFin_congr (fun i => ?_)
        cases decEq i k' with
        | isTrue hik => subst hik; simp
        | isFalse hik =>
          have : i.castSucc ≠ k'.castSucc := fun h => hik (Fin.castSucc_inj.mp h)
          simp [hik, this]
      rw [hcast, ih k']
      simp [hne]

private lemma sumFin_basisVec_eval {K : Type*} [CommRing K] {n : Nat}
    (f : Fin n → K) (x : Fin n) :
    sumFin (fun i : Fin n => f i * basisVec i x) = f x := by
  have hcongr : sumFin (fun i : Fin n => f i * basisVec i x) =
      sumFin (fun i : Fin n => if i = x then f x else 0) := by
    refine sumFin_congr (fun i => ?_)
    unfold basisVec
    cases decEq i x with
    | isTrue hix => subst hix; simp
    | isFalse hix =>
      have hxi : x ≠ i := fun h => hix h.symm
      simp [hix, hxi]
  rw [hcongr, sumFin_single]

private lemma exists_fin_not {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)]
    (h : ¬ ∀ i : Fin n, P i) : ∃ i : Fin n, ¬ P i := by
  induction n with
  | zero =>
    exfalso
    exact h (fun i => Fin.elim0 i)
  | succ n ih =>
    cases (inferInstance : Decidable (P (Fin.last n))) with
    | isFalse hlast => exact ⟨Fin.last n, hlast⟩
    | isTrue hlast =>
      have hprev : ¬ ∀ i : Fin n, P i.castSucc := by
        intro hall
        apply h
        intro i
        exact Fin.lastCases hlast hall i
      rcases ih hprev with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩

/-! ### Section 2: Walk operations, holonomy, and constructive non-coboundary loop -/

private def walkAppend {n : Nat} {adj : Fin n → Fin n → Bool} :
    {i j k : Fin n} → Walk adj i j → Walk adj j k → Walk adj i k
  | _, _, _, Walk.nil _, w₂ => w₂
  | _, _, _, Walk.cons h w₁, w₂ => Walk.cons h (walkAppend w₁ w₂)

private lemma walkHolonomy_append {n : Nat} {adj : Fin n → Fin n → Bool}
    (sign : Fin n → Fin n → Bool) {i j k : Fin n}
    (w₁ : Walk adj i j) (w₂ : Walk adj j k) :
    walkHolonomy sign (walkAppend w₁ w₂) =
      signMul (walkHolonomy sign w₁) (walkHolonomy sign w₂) := by
  induction w₁ with
  | nil _ =>
    simp only [walkAppend, walkHolonomy, signMul_true_left]
  | cons h w ih =>
    simp only [walkAppend, walkHolonomy, ih, signMul_assoc]

private def walkReverse {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ i j : Fin n, adj i j = true → adj j i = true) :
    {i j : Fin n} → Walk adj i j → Walk adj j i
  | _, _, Walk.nil i => Walk.nil i
  | _, _, Walk.cons (i := i) (j := j) h w =>
    walkAppend (walkReverse hsym w) (Walk.cons (hsym i j h) (Walk.nil i))

private lemma walkHolonomy_reverse {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ i j : Fin n, adj i j = true → adj j i = true)
    (sign : Fin n → Fin n → Bool)
    (hssym : ∀ i j : Fin n, adj i j = true → sign j i = sign i j)
    {i j : Fin n} (w : Walk adj i j) :
    walkHolonomy sign (walkReverse hsym w) = walkHolonomy sign w := by
  induction w with
  | nil _ => rfl
  | cons h w ih =>
    rename_i a b c
    simp only [walkReverse, walkHolonomy_append, walkHolonomy, ih, hssym a b h,
      signMul_true_left, signMul_comm]

private lemma walkHolonomy_of_coboundary {n : Nat} {adj : Fin n → Fin n → Bool}
    {sign : Fin n → Fin n → Bool} {s : Fin n → Bool}
    (hs : ∀ i j : Fin n, adj i j = true → sign i j = signMul (s i) (s j))
    {i j : Fin n} (w : Walk adj i j) :
    walkHolonomy sign w = signMul (s i) (s j) := by
  induction w with
  | nil a =>
    simp only [walkHolonomy, signMul_self]
  | cons h w ih =>
    rename_i a b c
    simp only [walkHolonomy, hs a b h, ih]
    cases s a <;> cases s b <;> cases s c <;> rfl

private def treeGauge {n : Nat} (atlas : FlatAtlas n) : Fin n → Bool :=
  fun i => walkHolonomy atlas.sign (atlas.connected i)

private lemma exists_bad_loop_of_not_coboundary {n : Nat} (atlas : FlatAtlas n)
    (hnc : ¬ IsCoboundary atlas) :
    ∃ w : Walk atlas.adj atlas.base atlas.base, walkHolonomy atlas.sign w = false := by
  have hnotall : ¬ ∀ i : Fin n, ∀ j : Fin n,
      atlas.adj i j = true → atlas.sign i j = signMul (treeGauge atlas i) (treeGauge atlas j) := by
    intro hall
    exact hnc ⟨treeGauge atlas, hall⟩
  rcases exists_fin_not hnotall with ⟨i, hi⟩
  rcases exists_fin_not hi with ⟨j, hj⟩
  have hadj : atlas.adj i j = true := by
    cases hbij : atlas.adj i j with
    | true => rfl
    | false =>
      exfalso
      exact hj (fun h => absurd h (by rw [hbij]; decide))
  have hne : atlas.sign i j ≠ signMul (treeGauge atlas i) (treeGauge atlas j) :=
    fun heq => hj (fun _ => heq)
  let w : Walk atlas.adj atlas.base atlas.base :=
    walkAppend (atlas.connected i)
      (Walk.cons hadj (walkReverse atlas.adj_symm (atlas.connected j)))
  refine ⟨w, ?_⟩
  dsimp [w]
  rw [walkHolonomy_append, walkHolonomy, walkHolonomy_reverse atlas.adj_symm atlas.sign atlas.sign_symm]
  change signMul (treeGauge atlas i) (signMul (atlas.sign i j) (treeGauge atlas j)) = false
  revert hne
  cases treeGauge atlas i <;> cases treeGauge atlas j <;> cases atlas.sign i j <;> decide

private lemma coboundary_iff_allLoopsTrivial {n : Nat} (atlas : FlatAtlas n) :
    IsCoboundary atlas ↔ AllLoopsTrivial atlas := by
  constructor
  · rintro ⟨s, hs⟩ i w
    rw [walkHolonomy_of_coboundary hs w, signMul_self]
  · intro hall
    refine ⟨treeGauge atlas, fun i j hij => ?_⟩
    let w : Walk atlas.adj atlas.base atlas.base :=
      walkAppend (atlas.connected i)
        (Walk.cons hij (walkReverse atlas.adj_symm (atlas.connected j)))
    have hw := hall atlas.base w
    dsimp [w] at hw
    rw [walkHolonomy_append, walkHolonomy,
      walkHolonomy_reverse atlas.adj_symm atlas.sign atlas.sign_symm] at hw
    change signMul (treeGauge atlas i) (signMul (atlas.sign i j) (treeGauge atlas j)) = true at hw
    revert hw
    cases treeGauge atlas i <;> cases treeGauge atlas j <;> cases atlas.sign i j <;> decide

/-! ### Section 3: Global sections (`H⁰`) and Proofs of Parts 1 & 2 -/

private lemma section_along_walk {n : Nat} (atlas : FlatAtlas n) {K : Type*} [CommRing K]
    {v : Fin n → K} (hv : IsGlobalSection atlas v) {i j : Fin n} (w : Walk atlas.adj i j) :
    v j = signVal (walkHolonomy atlas.sign w) * v i := by
  induction w with
  | nil a =>
    simp only [walkHolonomy, signVal, one_mul]
  | cons h w ih =>
    rename_i a b c
    simp only [walkHolonomy, signVal_mul]
    rw [ih, hv a b h]
    ring

private lemma globalSection_of_gauge {n : Nat} (atlas : FlatAtlas n) {K : Type*} [CommRing K]
    (s : Fin n → Bool)
    (hs : ∀ i j : Fin n, atlas.adj i j = true → atlas.sign i j = signMul (s i) (s j))
    (a : K) :
    IsGlobalSection atlas (fun i => signVal (signMul (s atlas.base) (s i)) * a) ∧
    signVal (signMul (s atlas.base) (s atlas.base)) * a = a := by
  constructor
  · intro i j hij
    dsimp only
    rw [hs i j hij, signVal_mul, signVal_mul, signVal_mul]
    calc
      signVal (s atlas.base) * signVal (s j) * a
          = signVal (s i) * signVal (s j) * (signVal (s atlas.base) * signVal (s i) * a) +
            (1 - signVal (s i) * signVal (s i)) * (signVal (s atlas.base) * signVal (s j) * a) := by
              ring
      _ = signVal (s i) * signVal (s j) * (signVal (s atlas.base) * signVal (s i) * a) := by
            rw [signVal_sq]; ring
  · rw [signMul_self, signVal, one_mul]

private lemma globalSection_eq_zero_of_not_coboundary {n : Nat} (atlas : FlatAtlas n)
    {K : Type*} [CommRing K] (twoInv : K) (htwo : (2 : K) * twoInv = 1)
    (hnc : ¬ IsCoboundary atlas) {v : Fin n → K} (hv : IsGlobalSection atlas v) :
    ∀ i : Fin n, v i = 0 := by
  rcases exists_bad_loop_of_not_coboundary atlas hnc with ⟨w, hw⟩
  have hloop := section_along_walk atlas hv w
  rw [hw, signVal] at hloop
  have hv0 : v atlas.base = 0 := by
    have h2 : (2 : K) * v atlas.base = 0 := by
      calc
        (2 : K) * v atlas.base = v atlas.base - (-1 * v atlas.base) := by ring
        _ = v atlas.base - v atlas.base := by rw [← hloop]
        _ = 0 := by ring
    calc
      v atlas.base = (2 * twoInv) * v atlas.base := by rw [htwo, one_mul]
      _ = twoInv * (2 * v atlas.base) := by ring
      _ = 0 := by rw [h2, mul_zero]
  intro i
  rw [section_along_walk atlas hv (atlas.connected i), hv0, mul_zero]

private theorem part1_proof : Part1 := by
  intro n atlas K _ twoInv htwo h10
  refine ⟨coboundary_iff_allLoopsTrivial atlas, ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    rcases globalSection_of_gauge atlas s hs (1 : K) with ⟨hsec, hbase⟩
    exact ⟨fun i => signVal (signMul (s atlas.base) (s i)) * 1, hsec,
      ⟨atlas.base, by dsimp only; rw [hbase]; exact h10⟩⟩
  · rintro ⟨v, hv, i, hi⟩
    cases (inferInstance : Decidable (∀ a : Fin n, ∀ b : Fin n,
        atlas.adj a b = true → atlas.sign a b = signMul (treeGauge atlas a) (treeGauge atlas b))) with
    | isTrue hall => exact ⟨treeGauge atlas, hall⟩
    | isFalse hnotall =>
      exfalso
      have hnc : ¬ IsCoboundary atlas := by
        intro hc
        have hall := (coboundary_iff_allLoopsTrivial atlas).mp hc
        apply hnotall
        intro a b hab
        let w : Walk atlas.adj atlas.base atlas.base :=
          walkAppend (atlas.connected a)
            (Walk.cons hab (walkReverse atlas.adj_symm (atlas.connected b)))
        have hw := hall atlas.base w
        dsimp [w] at hw
        rw [walkHolonomy_append, walkHolonomy,
          walkHolonomy_reverse atlas.adj_symm atlas.sign atlas.sign_symm] at hw
        change signMul (treeGauge atlas a) (signMul (atlas.sign a b) (treeGauge atlas b)) = true at hw
        revert hw
        cases treeGauge atlas a <;> cases treeGauge atlas b <;> cases atlas.sign a b <;> decide
      exact hi (globalSection_eq_zero_of_not_coboundary atlas twoInv htwo hnc hv i)

private theorem part2_proof : Part2 := by
  intro n atlas K _ twoInv htwo
  constructor
  · rintro ⟨s, hs⟩
    constructor
    · intro a
      rcases globalSection_of_gauge atlas s hs a with ⟨hsec, hbase⟩
      exact ⟨fun i => signVal (signMul (s atlas.base) (s i)) * a, hsec, hbase⟩
    · intro v₁ v₂ hv₁ hv₂ hbase
      funext i
      rw [section_along_walk atlas hv₁ (atlas.connected i),
        section_along_walk atlas hv₂ (atlas.connected i), hbase]
  · intro hnc v hv i
    exact globalSection_eq_zero_of_not_coboundary atlas twoInv htwo hnc hv i

/-! ### Section 4: Twisted 0-boundaries (`H₀ ≅ H²`) and Proof of Part 3 -/

private lemma inTwistedB0_eq {n : Nat} {atlas : FlatAtlas n} {K : Type*} [CommRing K]
    {f g : Fin n → K} (hf : InTwistedB0 atlas K f) (heq : ∀ x, f x = g x) :
    InTwistedB0 atlas K g := by
  have hfg : f = g := funext heq
  rw [← hfg]
  exact hf

private lemma inTwistedB0_sumFin {n m : Nat} {atlas : FlatAtlas n} {K : Type*} [CommRing K]
    (F : Fin m → Fin n → K) (hF : ∀ i : Fin m, InTwistedB0 atlas K (F i)) :
    InTwistedB0 atlas K (fun x => sumFin (fun i : Fin m => F i x)) := by
  induction m with
  | zero => exact InTwistedB0.zero
  | succ m ih =>
    have hprev := ih (fun i => F i.castSucc) (fun i => hF i.castSucc)
    have hlast := hF (Fin.last m)
    exact InTwistedB0.add hprev hlast

private lemma inTwistedB0_along_walk {n : Nat} (atlas : FlatAtlas n) (K : Type*) [CommRing K]
    {i j : Fin n} (w : Walk atlas.adj i j) :
    InTwistedB0 atlas K
      (fun x => basisVec j x - signVal (walkHolonomy atlas.sign w) * basisVec i x) := by
  induction w with
  | nil a =>
    refine inTwistedB0_eq InTwistedB0.zero (fun x => ?_)
    simp only [walkHolonomy, signVal, one_mul, sub_self]
  | @cons a b c h w ih =>
    have hedge : InTwistedB0 atlas K
        (fun x => basisVec b x - signVal (atlas.sign a b) * basisVec a x) :=
      InTwistedB0.edge a b h
    have hscaled : InTwistedB0 atlas K
        (fun x => signVal (walkHolonomy atlas.sign w) *
          (basisVec b x - signVal (atlas.sign a b) * basisVec a x)) :=
      InTwistedB0.smul _ hedge
    refine inTwistedB0_eq (InTwistedB0.add ih hscaled) (fun x => ?_)
    simp only [walkHolonomy, signVal_mul]
    ring

private lemma twistedAug_basisVec {n : Nat} {K : Type*} [CommRing K]
    (s : Fin n → Bool) (k : Fin n) :
    twistedAug (K := K) s (basisVec k) = signVal (s k) := by
  unfold twistedAug
  have hcongr : sumFin (fun i : Fin n => signVal (K := K) (s i) * basisVec (K := K) k i) =
      sumFin (fun i : Fin n => if i = k then signVal (K := K) (s k) else 0) := by
    refine sumFin_congr (fun i => ?_)
    unfold basisVec
    cases decEq i k with
    | isTrue hik => subst hik; simp
    | isFalse hik => simp [hik]
  rw [hcongr, sumFin_single]

private lemma twistedAug_zero_of_inTwistedB0 {n : Nat} (atlas : FlatAtlas n)
    {K : Type*} [CommRing K] (s : Fin n → Bool)
    (hs : ∀ i j : Fin n, atlas.adj i j = true → atlas.sign i j = signMul (s i) (s j))
    {f : Fin n → K} (hf : InTwistedB0 atlas K f) :
    twistedAug s f = 0 := by
  induction hf with
  | zero =>
    unfold twistedAug
    rw [sumFin_congr (g := fun _ : Fin n => (0 : K))]
    · exact sumFin_zero n
    · intro i; ring
  | edge i j h =>
    unfold twistedAug
    dsimp only
    have hsplit : sumFin (fun x : Fin n =>
        signVal (K := K) (s x) * (basisVec (K := K) j x - signVal (K := K) (atlas.sign i j) * basisVec (K := K) i x)) =
        sumFin (fun x : Fin n => signVal (K := K) (s x) * basisVec (K := K) j x) +
        sumFin (fun x : Fin n => (-signVal (K := K) (atlas.sign i j)) * (signVal (K := K) (s x) * basisVec (K := K) i x)) := by
      rw [← sumFin_add]
      refine sumFin_congr (fun x => ?_)
      ring
    rw [hsplit, sumFin_mul_left]
    change twistedAug s (basisVec j) + (-signVal (atlas.sign i j)) * twistedAug s (basisVec i) = 0
    rw [twistedAug_basisVec, twistedAug_basisVec, hs i j h, signVal_mul]
    calc
      signVal (K := K) (s j) + -(signVal (K := K) (s i) * signVal (K := K) (s j)) * signVal (K := K) (s i)
          = signVal (K := K) (s j) * (1 - signVal (K := K) (s i) * signVal (K := K) (s i)) := by ring
      _ = 0 := by rw [signVal_sq]; ring
  | add _ _ ih1 ih2 =>
    rename_i f₁ f₂ _ _
    unfold twistedAug at ih1 ih2 ⊢
    dsimp only
    have hsplit : sumFin (fun x : Fin n => signVal (K := K) (s x) * (f₁ x + f₂ x)) =
        sumFin (fun x : Fin n => signVal (K := K) (s x) * f₁ x) +
        sumFin (fun x : Fin n => signVal (K := K) (s x) * f₂ x) := by
      rw [← sumFin_add]
      refine sumFin_congr (fun x => ?_)
      ring
    rw [hsplit, ih1, ih2, add_zero]
  | smul c _ ih =>
    rename_i f₁ _
    unfold twistedAug at ih ⊢
    dsimp only
    have hpull : sumFin (fun x : Fin n => signVal (K := K) (s x) * (c * f₁ x)) =
        c * sumFin (fun x : Fin n => signVal (K := K) (s x) * f₁ x) := by
      rw [← sumFin_mul_left]
      refine sumFin_congr (fun x => ?_)
      ring
    rw [hpull, ih, mul_zero]

private theorem part3_proof : Part3 := by
  intro n atlas K _ twoInv htwo
  constructor
  · intro s hs
    constructor
    · intro f
      constructor
      · exact twistedAug_zero_of_inTwistedB0 atlas s hs
      · intro haug
        have hterm : ∀ i : Fin n, InTwistedB0 atlas K
            (fun x => f i * (basisVec i x -
              signVal (signMul (s atlas.base) (s i)) * basisVec atlas.base x)) := by
          intro i
          have hw := inTwistedB0_along_walk atlas K (atlas.connected i)
          rw [walkHolonomy_of_coboundary hs (atlas.connected i)] at hw
          exact InTwistedB0.smul (f i) hw
        have hsum := inTwistedB0_sumFin _ hterm
        refine inTwistedB0_eq hsum (fun x => ?_)
        have hsplit : sumFin (fun i : Fin n => f i * (basisVec i x -
            signVal (signMul (s atlas.base) (s i)) * basisVec atlas.base x)) =
            sumFin (fun i : Fin n => f i * basisVec i x) +
            sumFin (fun i : Fin n =>
              (signVal (s i) * f i) * (-(signVal (s atlas.base) * basisVec atlas.base x))) := by
          rw [← sumFin_add]
          refine sumFin_congr (fun i => ?_)
          rw [signVal_mul]
          ring
        rw [hsplit, sumFin_basisVec_eval, sumFin_mul_right]
        change f x + twistedAug s f * -(signVal (s atlas.base) * basisVec atlas.base x) = f x
        rw [haug, zero_mul, add_zero]
    · intro c
      refine ⟨fun x => (signVal (s atlas.base) * c) * basisVec atlas.base x, ?_⟩
      unfold twistedAug
      have hpull : sumFin (fun i : Fin n =>
          signVal (s i) * ((signVal (s atlas.base) * c) * basisVec atlas.base i)) =
          (signVal (s atlas.base) * c) * sumFin (fun i : Fin n => signVal (s i) * basisVec atlas.base i) := by
        rw [← sumFin_mul_left]
        refine sumFin_congr (fun i => ?_)
        ring
      rw [hpull]
      change (signVal (s atlas.base) * c) * twistedAug s (basisVec atlas.base) = c
      rw [twistedAug_basisVec]
      calc
        signVal (s atlas.base) * c * signVal (s atlas.base)
            = (signVal (s atlas.base) * signVal (s atlas.base)) * c := by ring
        _ = c := by rw [signVal_sq, one_mul]
  · intro hnc f
    rcases exists_bad_loop_of_not_coboundary atlas hnc with ⟨w, hw⟩
    have h2base : InTwistedB0 atlas K (fun x => (2 : K) * basisVec atlas.base x) := by
      have hwalk := inTwistedB0_along_walk atlas K w
      rw [hw, signVal] at hwalk
      refine inTwistedB0_eq hwalk (fun x => ?_)
      ring
    have hbase : InTwistedB0 atlas K (basisVec atlas.base) := by
      refine inTwistedB0_eq (InTwistedB0.smul twoInv h2base) (fun x => ?_)
      calc
        twoInv * ((2 : K) * basisVec atlas.base x)
            = (2 * twoInv) * basisVec atlas.base x := by ring
        _ = basisVec atlas.base x := by rw [htwo, one_mul]
    have hbasis : ∀ i : Fin n, InTwistedB0 atlas K (basisVec i) := by
      intro i
      have hwalk := inTwistedB0_along_walk atlas K (atlas.connected i)
      have hscaled := InTwistedB0.smul (signVal (walkHolonomy atlas.sign (atlas.connected i))) hbase
      refine inTwistedB0_eq (InTwistedB0.add hwalk hscaled) (fun x => ?_)
      ring
    have hsum := inTwistedB0_sumFin (fun i x => f i * basisVec i x)
      (fun i => InTwistedB0.smul (f i) (hbasis i))
    exact inTwistedB0_eq hsum (fun x => sumFin_basisVec_eval f x)

/-! ### Section 5: Orientation double cover and Proof of Part 4 -/

private lemma doubleReach_trans {n : Nat} {atlas : FlatAtlas n} {p q r : Fin n × Bool}
    (h₁ : DoubleReach atlas p q) (h₂ : DoubleReach atlas q r) :
    DoubleReach atlas p r := by
  induction h₁ with
  | refl _ => exact h₂
  | step hadj _ ih => exact DoubleReach.step hadj (ih h₂)

private lemma walk_to_doubleReach {n : Nat} (atlas : FlatAtlas n) {i j : Fin n}
    (w : Walk atlas.adj i j) :
    ∀ σ : Bool, DoubleReach atlas (i, σ) (j, signMul (walkHolonomy atlas.sign w) σ) := by
  induction w with
  | nil a =>
    intro σ
    simp only [walkHolonomy, signMul_true_left]
    exact DoubleReach.refl (a, σ)
  | cons h w ih =>
    rename_i a b c
    intro σ
    have hstep : doubleCoverAdj atlas (a, σ) (b, signMul (atlas.sign a b) σ) := ⟨h, rfl⟩
    have hrest := ih (signMul (atlas.sign a b) σ)
    have hsig : signMul (walkHolonomy atlas.sign w) (signMul (atlas.sign a b) σ) =
        signMul (walkHolonomy atlas.sign (Walk.cons h w)) σ := by
      simp only [walkHolonomy]
      cases atlas.sign a b <;> cases walkHolonomy atlas.sign w <;> cases σ <;> rfl
    rw [hsig] at hrest
    exact DoubleReach.step hstep hrest

private lemma doubleReach_preserves_gauge {n : Nat} {atlas : FlatAtlas n}
    {s : Fin n → Bool}
    (hs : ∀ i j : Fin n, atlas.adj i j = true → atlas.sign i j = signMul (s i) (s j))
    {p q : Fin n × Bool} (h : DoubleReach atlas p q) :
    signMul (s p.1) p.2 = signMul (s q.1) q.2 := by
  induction h with
  | refl _ => rfl
  | step hadj _ ih =>
    rename_i p' q' r' _
    rcases hadj with ⟨h1, h2⟩
    rw [← ih, h2, hs p'.1 q'.1 h1]
    cases s p'.1 <;> cases s q'.1 <;> cases p'.2 <;> rfl

private theorem part4_proof : Part4 := by
  intro n atlas K _ _twoInv _htwo
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hnotconn
      cases (inferInstance : Decidable (∀ a : Fin n, ∀ b : Fin n,
          atlas.adj a b = true → atlas.sign a b = signMul (treeGauge atlas a) (treeGauge atlas b))) with
      | isTrue hall => exact ⟨treeGauge atlas, hall⟩
      | isFalse hnotall =>
        exfalso
        have hnc : ¬ IsCoboundary atlas := by
          intro hc
          have hall := (coboundary_iff_allLoopsTrivial atlas).mp hc
          apply hnotall
          intro a b hab
          let w : Walk atlas.adj atlas.base atlas.base :=
            walkAppend (atlas.connected a)
              (Walk.cons hab (walkReverse atlas.adj_symm (atlas.connected b)))
          have hw := hall atlas.base w
          dsimp [w] at hw
          rw [walkHolonomy_append, walkHolonomy,
            walkHolonomy_reverse atlas.adj_symm atlas.sign atlas.sign_symm] at hw
          change signMul (treeGauge atlas a) (signMul (atlas.sign a b) (treeGauge atlas b)) = true at hw
          revert hw
          cases treeGauge atlas a <;> cases treeGauge atlas b <;> cases atlas.sign a b <;> decide
        apply hnotconn
        rcases exists_bad_loop_of_not_coboundary atlas hnc with ⟨w, hw⟩
        have hflip : ∀ σ : Bool, DoubleReach atlas (atlas.base, σ) (atlas.base, !σ) := by
          intro σ
          have hlift := walk_to_doubleReach atlas w σ
          rw [hw] at hlift
          have hnot : signMul false σ = !σ := by cases σ <;> rfl
          rw [hnot] at hlift
          exact hlift
        have hbase_all : ∀ σ₁ σ₂ : Bool, DoubleReach atlas (atlas.base, σ₁) (atlas.base, σ₂) := by
          intro σ₁ σ₂
          cases σ₁ <;> cases σ₂
          · exact DoubleReach.refl _
          · exact hflip false
          · exact hflip true
          · exact DoubleReach.refl _
        intro p q
        rcases p with ⟨i, σ⟩
        rcases q with ⟨j, τ⟩
        have h1 := walk_to_doubleReach atlas (walkReverse atlas.adj_symm (atlas.connected i)) σ
        have h2 := walk_to_doubleReach atlas (atlas.connected j) (signMul (treeGauge atlas j) τ)
        have hsig : signMul (walkHolonomy atlas.sign (atlas.connected j))
            (signMul (treeGauge atlas j) τ) = τ := by
          change signMul (treeGauge atlas j) (signMul (treeGauge atlas j) τ) = τ
          cases treeGauge atlas j <;> cases τ <;> rfl
        rw [hsig] at h2
        exact doubleReach_trans h1 (doubleReach_trans (hbase_all _ _) h2)
    · rintro ⟨s, hs⟩ hconn
      have hreach := hconn (atlas.base, true) (atlas.base, false)
      have heq := doubleReach_preserves_gauge hs hreach
      dsimp only at heq
      revert heq
      cases s atlas.base <;> decide
  · intro F ⟨hloc, hanti⟩
    constructor
    · intro i j hij
      have hstep : doubleCoverAdj atlas (i, true) (j, atlas.sign i j) := by
        exact ⟨hij, (signMul_true_right _).symm⟩
      have h1 := hloc (i, true) (j, atlas.sign i j) hstep
      cases hs : atlas.sign i j with
      | true =>
        rw [hs] at h1
        simp only [signVal, one_mul, h1]
      | false =>
        rw [hs] at h1
        have hneg := hanti j true
        simp only [Bool.not_true] at hneg
        rw [h1] at hneg
        simp only [signVal]
        calc
          F (j, true) = -(-F (j, true)) := by ring
          _ = -F (i, true) := by rw [← hneg]
          _ = -1 * F (i, true) := by ring
    · intro i σ
      cases σ with
      | true => simp [signVal]
      | false =>
        have hneg := hanti i true
        simp only [Bool.not_true] at hneg
        simp only [signVal, hneg]
        ring
  · intro v hv
    constructor
    · intro p q ⟨hadj, hsig⟩
      dsimp only
      rw [hsig, signVal_mul, hv p.1 q.1 hadj]
      calc
        signVal (atlas.sign p.1 q.1) * signVal p.2 * (signVal (atlas.sign p.1 q.1) * v p.1)
            = (signVal (atlas.sign p.1 q.1) * signVal (atlas.sign p.1 q.1)) * (signVal p.2 * v p.1) := by
              ring
        _ = signVal p.2 * v p.1 := by rw [signVal_sq, one_mul]
    · intro i σ
      dsimp only
      rw [signVal_not]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_284259.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
