import OMAStatements.S_mo_427797

/-!
# Proof of `mo-427797` — Probabilistic metric spaces as quantale-enriched categories

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
`OMA.S_mo_427797.main`:
1. Day convolution `conv V` makes `Dist V` an integral commutative finitary quantale
   and `dirac V : ENat → Dist V` a strict monoidal homomorphism.
2. For `V.bot ≠ V.top`, change-of-base along `dirac V` yields a full and faithful
   embedding `LawvereMet ↪ ProbMet V`.
3. The left adjoint `λ ⊣ δ` is unique, satisfies `λ(δ_d) = d`, and is strictly monoidal
   (`λ(φ ∗ ψ) = λ(φ) + λ(ψ)`) whenever `NoZeroDivisors V`.
4. Explicit positive witness (`boolQuantale`, `twoPtLawvere`) and negative witness
   (`luk3Quantale`, `halfConst`, `halfProbMet`).
-/

namespace OMA.P_mo_427797

open OMA.S_mo_427797

/-! ## Section 1: Elementary quantale and finite-join lemmas -/

private lemma mul_bot (V : IntegralQuantale) (x : V.Carrier) : V.mul x V.bot = V.bot := by
  rw [V.mul_comm, V.bot_mul]

private lemma mul_join (V : IntegralQuantale) (x y z : V.Carrier) :
    V.mul x (V.join y z) = V.join (V.mul x y) (V.mul x z) := by
  rw [V.mul_comm x (V.join y z), V.join_mul, V.mul_comm y x, V.mul_comm z x]

private lemma mul_mono (V : IntegralQuantale) {x₁ x₂ y₁ y₂ : V.Carrier}
    (hx : V.le x₁ x₂) (hy : V.le y₁ y₂) : V.le (V.mul x₁ y₁) (V.mul x₂ y₂) := by
  have hx' : V.join x₁ x₂ = x₂ :=
    V.le_antisymm (V.join_le hx (V.le_refl x₂)) (V.le_join_right x₁ x₂)
  have hy' : V.join y₁ y₂ = y₂ :=
    V.le_antisymm (V.join_le hy (V.le_refl y₂)) (V.le_join_right y₁ y₂)
  have h1 : V.le (V.mul x₁ y₁) (V.mul x₂ y₁) := by
    rw [← hx', V.join_mul]
    exact V.le_join_left _ _
  have h2 : V.le (V.mul x₂ y₁) (V.mul x₂ y₂) := by
    rw [← hy', mul_join]
    exact V.le_join_left _ _
  exact V.le_trans h1 h2

private lemma le_finJoin (V : IntegralQuantale) :
    ∀ (n : Nat) (f : Nat → V.Carrier) (i : Nat), i < n → V.le (f i) (finJoin V n f)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, i, hi => by
      dsimp only [finJoin]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact V.le_trans (le_finJoin V n f i hlt) (V.le_join_left _ _)
      · subst heq
        exact V.le_join_right _ _

private lemma finJoin_le (V : IntegralQuantale) :
    ∀ (n : Nat) (f : Nat → V.Carrier) (z : V.Carrier),
      (∀ i, i < n → V.le (f i) z) → V.le (finJoin V n f) z
  | 0, _, _, _ => V.bot_le _
  | n + 1, f, z, h =>
      V.join_le (finJoin_le V n f z (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

private lemma finJoin_mul_right (V : IntegralQuantale) :
    ∀ (n : Nat) (f : Nat → V.Carrier) (z : V.Carrier),
      V.mul (finJoin V n f) z = finJoin V n (fun i => V.mul (f i) z)
  | 0, _, z => V.bot_mul z
  | n + 1, f, z => by
      dsimp only [finJoin]
      rw [V.join_mul, finJoin_mul_right V n f z]

private lemma mul_finJoin_left (V : IntegralQuantale) (n : Nat) (z : V.Carrier)
    (f : Nat → V.Carrier) :
    V.mul z (finJoin V n f) = finJoin V n (fun i => V.mul z (f i)) := by
  rw [V.mul_comm, finJoin_mul_right]
  congr 1
  funext i
  exact V.mul_comm _ _

private lemma dist_ext {V : IntegralQuantale} {φ ψ : Dist V}
    (h : ∀ t : Nat, φ.val t = ψ.val t) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  funext t
  exact h t

private lemma dist_le_trans {V : IntegralQuantale} {φ ψ χ : Dist V}
    (h1 : Dist.le φ ψ) (h2 : Dist.le ψ χ) : Dist.le φ χ :=
  fun t => V.le_trans (h1 t) (h2 t)

private lemma conv_mono (V : IntegralQuantale) {φ₁ φ₂ ψ₁ ψ₂ : Dist V}
    (hφ : Dist.le φ₁ φ₂) (hψ : Dist.le ψ₁ ψ₂) :
    Dist.le (conv V φ₁ ψ₁) (conv V φ₂ ψ₂) := by
  intro u
  apply finJoin_le
  intro v hv
  exact V.le_trans (mul_mono V (hφ v) (hψ (u - v)))
    (le_finJoin V (u + 1) (fun w => V.mul (φ₂.val w) (ψ₂.val (u - w))) v hv)

/-! ## Section 2: Day-convolution quantale on `Dist V` and strict monoidality of `dirac V` -/

private lemma conv_comm_le (V : IntegralQuantale) (φ ψ : Dist V) (u : Nat) :
    V.le (convVal V φ ψ u) (convVal V ψ φ u) := by
  apply finJoin_le
  intro v hv
  have hvu : v ≤ u := Nat.le_of_lt_succ hv
  have hw : u - v < u + 1 := Nat.lt_succ_of_le (Nat.sub_le u v)
  have hsub : u - (u - v) = v := Nat.sub_sub_self hvu
  have hterm : V.mul (φ.val v) (ψ.val (u - v)) = V.mul (ψ.val (u - v)) (φ.val (u - (u - v))) := by
    rw [hsub, V.mul_comm]
  rw [hterm]
  exact le_finJoin V (u + 1) (fun w => V.mul (ψ.val w) (φ.val (u - w))) (u - v) hw

private lemma conv_comm (V : IntegralQuantale) (φ ψ : Dist V) :
    conv V φ ψ = conv V ψ φ :=
  dist_ext (fun u => V.le_antisymm (conv_comm_le V φ ψ u) (conv_comm_le V ψ φ u))

private lemma conv_assoc (V : IntegralQuantale) (φ ψ χ : Dist V) :
    conv V (conv V φ ψ) χ = conv V φ (conv V ψ χ) := by
  apply dist_ext
  intro u
  apply V.le_antisymm
  · apply finJoin_le
    intro v hv
    have hvu : v ≤ u := Nat.le_of_lt_succ hv
    change V.le (V.mul (convVal V φ ψ v) (χ.val (u - v))) (convVal V φ (conv V ψ χ) u)
    unfold convVal
    rw [finJoin_mul_right]
    apply finJoin_le
    intro a ha
    have hav : a ≤ v := Nat.le_of_lt_succ ha
    have hau : a ≤ u := Nat.le_trans hav hvu
    have hba : v - a ≤ u - a := Nat.sub_le_sub_right hvu a
    have hsub : (u - a) - (v - a) = u - v := by
      rw [Nat.sub_sub, Nat.add_sub_of_le hav]
    rw [V.mul_assoc, ← hsub]
    have hinner : V.le (V.mul (ψ.val (v - a)) (χ.val ((u - a) - (v - a))))
        (convVal V ψ χ (u - a)) :=
      le_finJoin V (u - a + 1) (fun w => V.mul (ψ.val w) (χ.val ((u - a) - w)))
        (v - a) (Nat.lt_succ_of_le hba)
    exact V.le_trans (mul_mono V (V.le_refl _) hinner)
      (le_finJoin V (u + 1) (fun w => V.mul (φ.val w) ((conv V ψ χ).val (u - w)))
        a (Nat.lt_succ_of_le hau))
  · apply finJoin_le
    intro a ha
    have hau : a ≤ u := Nat.le_of_lt_succ ha
    change V.le (V.mul (φ.val a) (convVal V ψ χ (u - a))) (convVal V (conv V φ ψ) χ u)
    unfold convVal
    rw [mul_finJoin_left]
    apply finJoin_le
    intro b hb
    have hba : b ≤ u - a := Nat.le_of_lt_succ hb
    have habu : a + b ≤ u := by
      have h1 : a + b ≤ a + (u - a) := Nat.add_le_add_left hba a
      rw [Nat.add_sub_of_le hau] at h1
      exact h1
    have hsub1 : (a + b) - a = b := Nat.add_sub_cancel_left a b
    have hsub2 : u - (a + b) = (u - a) - b := (Nat.sub_sub u a b).symm
    have hstep : V.mul (φ.val a) (V.mul (ψ.val b) (χ.val (u - a - b))) =
        V.mul (V.mul (φ.val a) (ψ.val (a + b - a))) (χ.val (u - (a + b))) := by
      rw [← V.mul_assoc, hsub1, hsub2]
    rw [hstep]
    have hinner : V.le (V.mul (φ.val a) (ψ.val (a + b - a))) (convVal V φ ψ (a + b)) :=
      le_finJoin V (a + b + 1) (fun w => V.mul (φ.val w) (ψ.val (a + b - w)))
        a (Nat.lt_succ_of_le (Nat.le_add_right a b))
    exact V.le_trans (mul_mono V hinner (V.le_refl _))
      (le_finJoin V (u + 1) (fun w => V.mul ((conv V φ ψ).val w) (χ.val (u - w)))
        (a + b) (Nat.lt_succ_of_le habu))

private lemma conv_unit_left (V : IntegralQuantale) (φ : Dist V) :
    conv V (dirac V (some 0)) φ = φ := by
  apply dist_ext
  intro u
  apply V.le_antisymm
  · apply finJoin_le
    intro v _
    have h0 : (dirac V (some 0)).val v = V.top := by
      change (if 0 ≤ v then V.top else V.bot) = V.top
      exact if_pos (Nat.zero_le v)
    rw [h0, V.top_mul]
    exact φ.mono (Nat.sub_le u v)
  · have hle := le_finJoin V (u + 1)
      (fun v => V.mul ((dirac V (some 0)).val v) (φ.val (u - v))) 0 (Nat.zero_lt_succ u)
    have h0 : (dirac V (some 0)).val 0 = V.top := by
      change (if 0 ≤ 0 then V.top else V.bot) = V.top
      exact if_pos (Nat.le_refl 0)
    rw [h0, V.top_mul, Nat.sub_zero] at hle
    exact hle

private lemma conv_join_left (V : IntegralQuantale) (φ ψ χ : Dist V) :
    conv V (Dist.join φ ψ) χ = Dist.join (conv V φ χ) (conv V ψ χ) := by
  apply dist_ext
  intro u
  apply V.le_antisymm
  · apply finJoin_le
    intro v hv
    change V.le (V.mul (V.join (φ.val v) (ψ.val v)) (χ.val (u - v)))
      (V.join (convVal V φ χ u) (convVal V ψ χ u))
    rw [V.join_mul]
    exact V.join_le
      (V.le_trans (le_finJoin V (u + 1) (fun w => V.mul (φ.val w) (χ.val (u - w))) v hv)
        (V.le_join_left _ _))
      (V.le_trans (le_finJoin V (u + 1) (fun w => V.mul (ψ.val w) (χ.val (u - w))) v hv)
        (V.le_join_right _ _))
  · apply V.join_le
    · exact conv_mono V (fun t => V.le_join_left _ _) (fun t => V.le_refl _) u
    · exact conv_mono V (fun t => V.le_join_right _ _) (fun t => V.le_refl _) u

private lemma conv_bot_left (V : IntegralQuantale) (φ : Dist V) :
    conv V (Dist.bot V) φ = Dist.bot V := by
  apply dist_ext
  intro u
  apply V.le_antisymm
  · apply finJoin_le
    intro v _
    change V.le (V.mul V.bot (φ.val (u - v))) V.bot
    rw [V.bot_mul]
    exact V.le_refl _
  · exact V.bot_le _

private lemma dirac_add (V : IntegralQuantale) (a b : ENat) :
    dirac V (ENat.add a b) = conv V (dirac V a) (dirac V b) := by
  cases a with
  | none =>
      exact (conv_bot_left V (dirac V b)).symm
  | some m =>
      cases b with
      | none =>
          rw [conv_comm]
          exact (conv_bot_left V (dirac V (some m))).symm
      | some n =>
          apply dist_ext
          intro u
          apply V.le_antisymm
          · change V.le (if m + n ≤ u then V.top else V.bot)
              (convVal V (dirac V (some m)) (dirac V (some n)) u)
            by_cases hmn : m + n ≤ u
            · rw [if_pos hmn]
              have hmu : m ≤ u := Nat.le_trans (Nat.le_add_right m n) hmn
              have hnu : n ≤ u - m := Nat.le_sub_of_add_le' hmn
              have hle := le_finJoin V (u + 1)
                (fun v => V.mul ((dirac V (some m)).val v) ((dirac V (some n)).val (u - v)))
                m (Nat.lt_succ_of_le hmu)
              have hm : (dirac V (some m)).val m = V.top := by
                change (if m ≤ m then V.top else V.bot) = V.top
                exact if_pos (Nat.le_refl m)
              have hn : (dirac V (some n)).val (u - m) = V.top := by
                change (if n ≤ u - m then V.top else V.bot) = V.top
                exact if_pos hnu
              rw [hm, hn, V.top_mul] at hle
              exact hle
            · rw [if_neg hmn]
              exact V.bot_le _
          · change V.le (convVal V (dirac V (some m)) (dirac V (some n)) u)
              (if m + n ≤ u then V.top else V.bot)
            by_cases hmn : m + n ≤ u
            · rw [if_pos hmn]
              exact V.le_top _
            · rw [if_neg hmn]
              apply finJoin_le
              intro v hv
              have hvu : v ≤ u := Nat.le_of_lt_succ hv
              by_cases hmv : m ≤ v
              · have hnv : ¬ (n ≤ u - v) := by
                  intro hnv
                  have h1 : m + n ≤ v + (u - v) := Nat.add_le_add hmv hnv
                  rw [Nat.add_sub_of_le hvu] at h1
                  exact hmn h1
                have hzero : (dirac V (some n)).val (u - v) = V.bot := by
                  change (if n ≤ u - v then V.top else V.bot) = V.bot
                  exact if_neg hnv
                rw [hzero, mul_bot]
                exact V.le_refl _
              · have hzero : (dirac V (some m)).val v = V.bot := by
                  change (if m ≤ v then V.top else V.bot) = V.bot
                  exact if_neg hmv
                rw [hzero, V.bot_mul]
                exact V.le_refl _

/-! ## Section 3: Order-reversing `dirac V` and full-and-faithful embedding `LawvereMet ↪ ProbMet V` -/

private lemma dirac_le_of_enat_le (V : IntegralQuantale) {a b : ENat}
    (h : ENat.le b a) : Dist.le (dirac V a) (dirac V b) := by
  cases a with
  | none =>
      intro t
      exact V.bot_le _
  | some m =>
      cases b with
      | none => exact False.elim h
      | some n =>
          intro t
          change V.le (if m ≤ t then V.top else V.bot) (if n ≤ t then V.top else V.bot)
          by_cases hmt : m ≤ t
          · have hnt : n ≤ t := Nat.le_trans h hmt
            rw [if_pos hmt, if_pos hnt]
            exact V.le_refl _
          · rw [if_neg hmt]
            exact V.bot_le _

private lemma enat_le_of_dirac_le (V : IntegralQuantale) (hnt : V.bot ≠ V.top)
    {a b : ENat} (h : Dist.le (dirac V a) (dirac V b)) : ENat.le b a := by
  cases a with
  | none =>
      cases b <;> trivial
  | some m =>
      cases b with
      | none =>
          have hm := h m
          change V.le (if m ≤ m then V.top else V.bot) V.bot at hm
          rw [if_pos (Nat.le_refl m)] at hm
          exact False.elim (hnt (V.le_antisymm (V.bot_le V.top) hm))
      | some n =>
          change n ≤ m
          by_cases hnm : n ≤ m
          · exact hnm
          · have hm := h m
            change V.le (if m ≤ m then V.top else V.bot) (if n ≤ m then V.top else V.bot) at hm
            rw [if_pos (Nat.le_refl m), if_neg hnm] at hm
            exact False.elim (hnt (V.le_antisymm (V.bot_le V.top) hm))

private lemma dirac_le_iff (V : IntegralQuantale) (hnt : V.bot ≠ V.top) (a b : ENat) :
    Dist.le (dirac V a) (dirac V b) ↔ ENat.le b a :=
  ⟨enat_le_of_dirac_le V hnt, dirac_le_of_enat_le V⟩

private def lawvereToProb (V : IntegralQuantale) (M : LawvereMet) : ProbMet V where
  X := M.X
  prob := fun x y => dirac V (M.dist x y)
  prob_self := fun x => congrArg (dirac V) (M.dist_self x)
  prob_triangle := fun x y z => by
    rw [← dirac_add V (M.dist x y) (M.dist y z)]
    exact dirac_le_of_enat_le V (M.dist_triangle x y z)

/-! ## Section 4: Left adjoint `λ ⊣ δ` and strict monoidality under `NoZeroDivisors` -/

private lemma enat_le_refl : ∀ d : ENat, ENat.le d d
  | none => trivial
  | some n => Nat.le_refl n

private lemma enat_le_antisymm : ∀ {a b : ENat}, ENat.le a b → ENat.le b a → a = b
  | none, none, _, _ => rfl
  | none, some _, h, _ => False.elim h
  | some _, none, _, h => False.elim h
  | some _, some _, h1, h2 => congrArg some (Nat.le_antisymm h1 h2)

private lemma leftAdjoint_unique (V : IntegralQuantale) (φ : Dist V) (d₁ d₂ : ENat)
    (h1 : IsLeftAdjointVal V φ d₁) (h2 : IsLeftAdjointVal V φ d₂) : d₁ = d₂ := by
  have hle1 : ENat.le d₁ d₂ := (h2 d₁).mpr ((h1 d₁).mp (enat_le_refl d₁))
  have hle2 : ENat.le d₂ d₁ := (h1 d₂).mpr ((h2 d₂).mp (enat_le_refl d₂))
  exact enat_le_antisymm hle1 hle2

private lemma leftAdjoint_dirac (V : IntegralQuantale) (hnt : V.bot ≠ V.top) (d : ENat) :
    IsLeftAdjointVal V (dirac V d) d :=
  fun e => (dirac_le_iff V hnt d e).symm

private lemma val_ne_bot_of_leftAdjoint_some (V : IntegralQuantale) (φ : Dist V) (m : Nat)
    (h : IsLeftAdjointVal V φ (some m)) : φ.val m ≠ V.bot := by
  intro hm
  have hle : Dist.le φ (dirac V (some (m + 1))) := by
    intro t
    change V.le (φ.val t) (if m + 1 ≤ t then V.top else V.bot)
    by_cases ht : m + 1 ≤ t
    · rw [if_pos ht]
      exact V.le_top _
    · rw [if_neg ht]
      have htm : t ≤ m := Nat.le_of_lt_succ (Nat.lt_of_not_ge ht)
      have h1 : V.le (φ.val t) (φ.val m) := φ.mono htm
      rw [hm] at h1
      exact h1
  have hbad : ENat.le (some (m + 1)) (some m) := (h (some (m + 1))).mpr hle
  exact Nat.not_succ_le_self m hbad

private lemma leftAdjoint_conv (V : IntegralQuantale) (hnzd : NoZeroDivisors V)
    (φ ψ : Dist V) (a b : ENat)
    (ha : IsLeftAdjointVal V φ a) (hb : IsLeftAdjointVal V ψ b) :
    IsLeftAdjointVal V (conv V φ ψ) (ENat.add a b) := by
  intro e
  constructor
  · intro he
    have hφ : Dist.le φ (dirac V a) := (ha a).mp (enat_le_refl a)
    have hψ : Dist.le ψ (dirac V b) := (hb b).mp (enat_le_refl b)
    have h1 : Dist.le (conv V φ ψ) (conv V (dirac V a) (dirac V b)) := conv_mono V hφ hψ
    rw [← dirac_add V a b] at h1
    exact dist_le_trans h1 (dirac_le_of_enat_le V he)
  · intro hconv
    cases a with
    | none =>
        cases e <;> trivial
    | some m =>
        cases b with
        | none =>
            cases e <;> trivial
        | some n =>
            have hφ : φ.val m ≠ V.bot := val_ne_bot_of_leftAdjoint_some V φ m ha
            have hψ : ψ.val n ≠ V.bot := val_ne_bot_of_leftAdjoint_some V ψ n hb
            have hmul : V.mul (φ.val m) (ψ.val n) ≠ V.bot := by
              intro hzero
              rcases hnzd (φ.val m) (ψ.val n) hzero with h1 | h2
              · exact hφ h1
              · exact hψ h2
            have hterm : V.le (V.mul (φ.val m) (ψ.val n)) (convVal V φ ψ (m + n)) := by
              have hle := le_finJoin V (m + n + 1)
                (fun v => V.mul (φ.val v) (ψ.val (m + n - v))) m
                (Nat.lt_succ_of_le (Nat.le_add_right m n))
              rw [Nat.add_sub_cancel_left] at hle
              exact hle
            cases e with
            | none =>
                have hbot : V.le (V.mul (φ.val m) (ψ.val n)) V.bot :=
                  V.le_trans hterm (hconv (m + n))
                exact False.elim (hmul (V.le_antisymm hbot (V.bot_le _)))
            | some k =>
                change k ≤ m + n
                by_cases hk : k ≤ m + n
                · exact hk
                · have hle := hconv (m + n)
                  change V.le (convVal V φ ψ (m + n)) (if k ≤ m + n then V.top else V.bot) at hle
                  rw [if_neg hk] at hle
                  have hbot : V.le (V.mul (φ.val m) (ψ.val n)) V.bot := V.le_trans hterm hle
                  exact False.elim (hmul (V.le_antisymm hbot (V.bot_le _)))

/-! ## Section 5: Positive (`boolQuantale`) and negative (`luk3Quantale`) witnesses -/

private lemma boolQuantale_noZeroDivisors : NoZeroDivisors boolQuantale := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolQuantale]

private lemma twoPt_dirac_ne :
    dirac boolQuantale (twoPtLawvere.dist false true) ≠ dirac boolQuantale (some 0) := by
  intro h
  have h0 := congrArg (fun d : Dist boolQuantale => d.val 0) h
  exact Bool.false_ne_true h0

private lemma luk3_not_noZeroDivisors : ¬ NoZeroDivisors luk3Quantale := by
  intro h
  have h11 : luk3Quantale.mul ⟨1, by decide⟩ ⟨1, by decide⟩ = luk3Quantale.bot := rfl
  rcases h ⟨1, by decide⟩ ⟨1, by decide⟩ h11 with h1 | h1 <;>
    exact absurd (congrArg Fin.val h1) (by decide)

private lemma halfConst_leftAdjoint : IsLeftAdjointVal luk3Quantale halfConst (some 0) := by
  intro e
  cases e with
  | none =>
      constructor
      · intro h; exact False.elim h
      · intro h
        have h0 : (1 : Nat) ≤ 0 := h 0
        exact absurd h0 (by decide)
  | some k =>
      cases k with
      | zero =>
          constructor
          · intro _ t
            change (1 : Nat) ≤ (if 0 ≤ t then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val
            rw [if_pos (Nat.zero_le t)]
            exact Nat.le_succ 1
          · intro _; exact Nat.le_refl 0
      | succ k =>
          constructor
          · intro h; exact absurd h (Nat.not_succ_le_zero k)
          · intro h
            have h0 := h 0
            change (1 : Nat) ≤ (if k + 1 ≤ 0 then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val at h0
            rw [if_neg (Nat.not_succ_le_zero k)] at h0
            exact absurd h0 (by decide)

private lemma halfConst_conv_eq_bot :
    conv luk3Quantale halfConst halfConst = Dist.bot luk3Quantale := by
  apply dist_ext
  intro u
  apply luk3Quantale.le_antisymm
  · apply finJoin_le
    intro _ _
    exact Nat.le_refl 0
  · exact luk3Quantale.bot_le _

private lemma halfConst_conv_leftAdjoint :
    IsLeftAdjointVal luk3Quantale (conv luk3Quantale halfConst halfConst) none := by
  rw [halfConst_conv_eq_bot]
  intro e
  constructor
  · intro _ t
    exact luk3Quantale.bot_le _
  · intro _
    cases e <;> trivial

private def halfProbMet : ProbMet luk3Quantale where
  X := Bool
  prob := fun a b => if a = b then dirac luk3Quantale (some 0) else halfConst
  prob_self := fun a => if_pos rfl
  prob_triangle := fun a b c => by
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, conv_unit_left]
      exact fun t => luk3Quantale.le_refl _
    · by_cases hbc : b = c
      · subst hbc
        rw [if_pos rfl, conv_comm, conv_unit_left]
        exact fun t => luk3Quantale.le_refl _
      · rw [if_neg hab, if_neg hbc, halfConst_conv_eq_bot]
        exact fun t => luk3Quantale.bot_le _

private lemma halfConst_ne_dirac (d : ENat) : halfConst ≠ dirac luk3Quantale d := by
  intro h
  cases d with
  | none =>
      have h0 := congrArg (fun φ : Dist luk3Quantale => (φ.val 0).val) h
      exact absurd h0 (by decide)
  | some k =>
      have hk := congrArg (fun φ : Dist luk3Quantale => (φ.val k).val) h
      change (1 : Nat) = (if k ≤ k then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val at hk
      rw [if_pos (Nat.le_refl k)] at hk
      exact absurd hk (by decide)

/-! ## Section 6: Final assembly -/

private theorem main_proved : type_of% @OMA.S_mo_427797.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V
    exact ⟨conv_assoc V, conv_comm V, conv_unit_left V, conv_join_left V,
      conv_bot_left V, dirac_add V⟩
  · intro V hnt
    refine ⟨lawvereToProb V, fun M => Equiv.refl M.X, fun _ _ _ => rfl, ?_⟩
    intro M N f
    constructor
    · intro hf x y
      exact dirac_le_of_enat_le V (hf x y)
    · intro hf x y
      exact enat_le_of_dirac_le V hnt (hf x y)
  · intro V hnt
    exact ⟨leftAdjoint_unique V, leftAdjoint_dirac V hnt,
      fun hnzd => leftAdjoint_conv V hnzd⟩
  · exact ⟨Bool.false_ne_true, boolQuantale_noZeroDivisors, rfl, twoPt_dirac_ne⟩
  · refine ⟨fun h => absurd (congrArg Fin.val h) (by decide), luk3_not_noZeroDivisors,
      halfConst_leftAdjoint, halfConst_conv_leftAdjoint, ?_⟩
    exact ⟨halfProbMet, Equiv.refl Bool, halfConst_ne_dirac⟩

end OMA.P_mo_427797

theorem OMA.solution : type_of% @OMA.S_mo_427797.main :=
  OMA.P_mo_427797.main_proved
