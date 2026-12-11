import OMAStatements.S_mo_486863

open OMA.S_mo_486863

/-! ### Section 1: `ratCeil` characterization and linear-order helpers -/

private lemma le_ratCeil (q : ℚ) : q ≤ (ratCeil q : ℚ) := by
  have hdnz : q.den ≠ 0 := q.den_nz
  have hdpos : (0 : Int) < (q.den : Int) := by omega
  have hdqpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hdpos
  have hinvpos : (0 : ℚ) < (q.den : ℚ)⁻¹ := Rat.inv_pos.mpr hdqpos
  have hdqne : (q.den : ℚ) ≠ 0 := ne_of_gt hdqpos
  have hdiv : (q.den : Int) * ((-q.num) / (q.den : Int)) + (-q.num) % (q.den : Int) = -q.num :=
    Int.mul_ediv_add_emod (-q.num) (q.den : Int)
  have hr0 : 0 ≤ (-q.num) % (q.den : Int) := Int.emod_nonneg (-q.num) (by omega)
  have hnum_le : q.num ≤ (q.den : Int) * ratCeil q := by
    unfold ratCeil
    have hmul : (q.den : Int) * (-((-q.num) / (q.den : Int))) =
        -((q.den : Int) * ((-q.num) / (q.den : Int))) := by ring
    omega
  have hnum_q : (q.num : ℚ) ≤ (q.den : ℚ) * (ratCeil q : ℚ) := by
    exact_mod_cast hnum_le
  have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
    rw [← Rat.div_def, Rat.num_div_den]
  have hdiff_nonneg : 0 ≤ (q.den : ℚ) * (ratCeil q : ℚ) - (q.num : ℚ) :=
    (Rat.le_iff_sub_nonneg _ _).mp hnum_q
  have hprod_nonneg : 0 ≤ ((q.den : ℚ) * (ratCeil q : ℚ) - (q.num : ℚ)) * (q.den : ℚ)⁻¹ :=
    Rat.mul_nonneg hdiff_nonneg (le_of_lt hinvpos)
  have heq : (ratCeil q : ℚ) - q =
      ((q.den : ℚ) * (ratCeil q : ℚ) - (q.num : ℚ)) * (q.den : ℚ)⁻¹ := by
    calc
      (ratCeil q : ℚ) - q = (ratCeil q : ℚ) - (q.num : ℚ) * (q.den : ℚ)⁻¹ :=
        congrArg ((ratCeil q : ℚ) - ·) hq
      _ = (ratCeil q : ℚ) * ((q.den : ℚ) * (q.den : ℚ)⁻¹) - (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
        rw [mul_inv_cancel₀ hdqne, mul_one]
      _ = ((q.den : ℚ) * (ratCeil q : ℚ) - (q.num : ℚ)) * (q.den : ℚ)⁻¹ := by ring
  exact (Rat.le_iff_sub_nonneg _ _).mpr (heq ▸ hprod_nonneg)

private lemma ratCeil_sub_one_lt (q : ℚ) : (ratCeil q : ℚ) - 1 < q := by
  have hdnz : q.den ≠ 0 := q.den_nz
  have hdpos : (0 : Int) < (q.den : Int) := by omega
  have hdqpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hdpos
  have hinvpos : (0 : ℚ) < (q.den : ℚ)⁻¹ := Rat.inv_pos.mpr hdqpos
  have hdqne : (q.den : ℚ) ≠ 0 := ne_of_gt hdqpos
  have hdiv : (q.den : Int) * ((-q.num) / (q.den : Int)) + (-q.num) % (q.den : Int) = -q.num :=
    Int.mul_ediv_add_emod (-q.num) (q.den : Int)
  have hrlt : (-q.num) % (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos (-q.num) hdpos
  have hlt_int : (q.den : Int) * (ratCeil q - 1) < q.num := by
    unfold ratCeil
    have hmul : (q.den : Int) * (-((-q.num) / (q.den : Int)) - 1) =
        -((q.den : Int) * ((-q.num) / (q.den : Int))) - (q.den : Int) := by ring
    omega
  have hlt_q : (q.den : ℚ) * ((ratCeil q : ℚ) - 1) < (q.num : ℚ) := by
    exact_mod_cast hlt_int
  have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
    rw [← Rat.div_def, Rat.num_div_den]
  have hdiff_pos : 0 < (q.num : ℚ) - (q.den : ℚ) * ((ratCeil q : ℚ) - 1) :=
    (Rat.lt_iff_sub_pos _ _).mp hlt_q
  have hprod_pos : 0 < ((q.num : ℚ) - (q.den : ℚ) * ((ratCeil q : ℚ) - 1)) * (q.den : ℚ)⁻¹ :=
    Rat.mul_pos hdiff_pos hinvpos
  have heq : q - ((ratCeil q : ℚ) - 1) =
      ((q.num : ℚ) - (q.den : ℚ) * ((ratCeil q : ℚ) - 1)) * (q.den : ℚ)⁻¹ := by
    calc
      q - ((ratCeil q : ℚ) - 1) = (q.num : ℚ) * (q.den : ℚ)⁻¹ - ((ratCeil q : ℚ) - 1) :=
        congrArg (· - ((ratCeil q : ℚ) - 1)) hq
      _ = (q.num : ℚ) * (q.den : ℚ)⁻¹ - ((ratCeil q : ℚ) - 1) * ((q.den : ℚ) * (q.den : ℚ)⁻¹) := by
        rw [mul_inv_cancel₀ hdqne, mul_one]
      _ = ((q.num : ℚ) - (q.den : ℚ) * ((ratCeil q : ℚ) - 1)) * (q.den : ℚ)⁻¹ := by ring
  exact (Rat.lt_iff_sub_pos _ _).mpr (heq ▸ hprod_pos)

private lemma ratCeil_int (m : Int) : ratCeil (m : ℚ) = m := by
  have h1 : (m : ℚ) ≤ (ratCeil (m : ℚ) : ℚ) := le_ratCeil (m : ℚ)
  have h2 : (ratCeil (m : ℚ) : ℚ) - 1 < (m : ℚ) := ratCeil_sub_one_lt (m : ℚ)
  have h1i : m ≤ ratCeil (m : ℚ) := by exact_mod_cast h1
  have h2i : ratCeil (m : ℚ) - 1 < m := by exact_mod_cast h2
  omega

private lemma ratCeil_eq_self_iff (q : ℚ) :
    (ratCeil q : ℚ) = q ↔ ∃ m : Int, q = (m : ℚ) := by
  constructor
  · intro h
    exact ⟨ratCeil q, h.symm⟩
  · rintro ⟨m, rfl⟩
    rw [ratCeil_int]

private lemma ratCeil_add_ge (a b : ℚ) :
    a + b ≤ (ratCeil a : ℚ) + (ratCeil b : ℚ) :=
  add_le_add (le_ratCeil a) (le_ratCeil b)

private lemma ratCeil_add_eq_iff (a b : ℚ) :
    (ratCeil a : ℚ) + (ratCeil b : ℚ) = a + b ↔
      (∃ m : Int, a = (m : ℚ)) ∧ (∃ n : Int, b = (n : ℚ)) := by
  constructor
  · intro heq
    have ha : a ≤ (ratCeil a : ℚ) := le_ratCeil a
    have hb : b ≤ (ratCeil b : ℚ) := le_ratCeil b
    have ha_eq : (ratCeil a : ℚ) = a := by
      have hle : (ratCeil a : ℚ) ≤ a := by
        have h1 : (ratCeil a : ℚ) - a = b - (ratCeil b : ℚ) := by
          calc
            (ratCeil a : ℚ) - a = ((ratCeil a : ℚ) + (ratCeil b : ℚ)) - (a + b) + (b - (ratCeil b : ℚ)) := by ring
            _ = b - (ratCeil b : ℚ) := by rw [heq]; ring
        have h2 : b - (ratCeil b : ℚ) ≤ 0 := sub_nonpos.mpr hb
        have h3 : (ratCeil a : ℚ) - a ≤ 0 := by rw [h1]; exact h2
        exact sub_nonpos.mp h3
      exact le_antisymm hle ha
    have hb_eq : (ratCeil b : ℚ) = b := by
      calc
        (ratCeil b : ℚ) = ((ratCeil a : ℚ) + (ratCeil b : ℚ)) - (ratCeil a : ℚ) := by ring
        _ = (a + b) - a := by rw [heq, ha_eq]
        _ = b := by ring
    exact ⟨(ratCeil_eq_self_iff a).mp ha_eq, (ratCeil_eq_self_iff b).mp hb_eq⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    rw [ratCeil_int, ratCeil_int]

/-! ### Section 2: `sumFinQ` and `dotQ` linear algebra helpers -/

private lemma sumFinQ_zero (n : Nat) :
    sumFinQ (fun _ : Fin n => (0 : ℚ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinQ, ih, add_zero]

private lemma sumFinQ_congr {n : Nat} {f g : Fin n → ℚ}
    (h : ∀ i, f i = g i) : sumFinQ f = sumFinQ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma sumFinQ_add {n : Nat} (f g : Fin n → ℚ) :
    sumFinQ (fun i => f i + g i) = sumFinQ f + sumFinQ g := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma sumFinQ_sub {n : Nat} (f g : Fin n → ℚ) :
    sumFinQ (fun i => f i - g i) = sumFinQ f - sumFinQ g := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma sumFinQ_neg {n : Nat} (f : Fin n → ℚ) :
    sumFinQ (fun i => -f i) = -sumFinQ f := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc)]
    ring

private lemma sumFinQ_mul_left {n : Nat} (c : ℚ) (f : Fin n → ℚ) :
    sumFinQ (fun i => c * f i) = c * sumFinQ f := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc)]
    ring

private lemma sumFinQ_comm {d r : Nat} (F : Fin d → Fin r → ℚ) :
    sumFinQ (fun j : Fin d => sumFinQ (fun i : Fin r => F j i)) =
    sumFinQ (fun i : Fin r => sumFinQ (fun j : Fin d => F j i)) := by
  induction d with
  | zero =>
    simp only [sumFinQ]
    symm
    exact sumFinQ_zero r
  | succ d ih =>
    simp only [sumFinQ]
    rw [ih (fun j i => F j.castSucc i)]
    symm
    exact sumFinQ_add (fun i => sumFinQ (fun j : Fin d => F j.castSucc i)) (fun i => F (Fin.last d) i)

private lemma sumFinQ_single {n : Nat} (k : Fin n) (v : ℚ) :
    sumFinQ (fun i : Fin n => if k = i then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFinQ]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hzero : sumFinQ (fun i : Fin n => if Fin.last n = i.castSucc then v else 0) = 0 := by
        rw [sumFinQ_congr (g := fun _ : Fin n => (0 : ℚ))]
        · exact sumFinQ_zero n
        · intro i
          have hne : Fin.last n ≠ i.castSucc := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h).symm
          simp [hne]
      rw [hzero, zero_add]
      simp
    · have hne : k'.castSucc ≠ Fin.last n := fun h =>
        Nat.ne_of_lt k'.isLt (congrArg Fin.val h)
      have hcast : sumFinQ (fun i : Fin n => if k'.castSucc = i.castSucc then v else 0) =
          sumFinQ (fun i : Fin n => if k' = i then v else 0) := by
        refine sumFinQ_congr (fun i => ?_)
        cases decEq k' i with
        | isTrue hki => subst hki; simp
        | isFalse hki =>
          have : k'.castSucc ≠ i.castSucc := fun h => hki (Fin.castSucc_inj.mp h)
          simp [hki, this]
      rw [hcast, ih k']
      simp [hne]

private lemma dotQ_neg_left {d : Nat} (u v : Vec d) :
    dotQ (fun j => -u j) v = -dotQ u v := by
  unfold dotQ
  rw [← sumFinQ_neg]
  refine sumFinQ_congr (fun j => ?_)
  ring

private lemma dotQ_add_left {d : Nat} (u₁ u₂ v : Vec d) :
    dotQ (fun j => u₁ j + u₂ j) v = dotQ u₁ v + dotQ u₂ v := by
  unfold dotQ
  rw [← sumFinQ_add]
  refine sumFinQ_congr (fun j => ?_)
  ring

private lemma dotQ_add_right {d : Nat} (u x y : Vec d) :
    dotQ u (vecAdd x y) = dotQ u x + dotQ u y := by
  unfold dotQ vecAdd
  rw [← sumFinQ_add]
  refine sumFinQ_congr (fun j => ?_)
  ring

private lemma dotQ_sub_right {d : Nat} (u x y : Vec d) :
    dotQ u (vecSub x y) = dotQ u x - dotQ u y := by
  unfold dotQ vecSub
  rw [← sumFinQ_sub]
  refine sumFinQ_congr (fun j => ?_)
  ring

private lemma dotQ_root_neg {d : Nat} (R : RootSys d) (α : Fin R.numRoots) (x : Vec d) :
    dotQ (R.roots (R.negIdx α)) x = -dotQ (R.roots α) x := by
  have h : R.roots (R.negIdx α) = fun j => -(R.roots α j) := funext (R.roots_neg α)
  rw [h, dotQ_neg_left]

private lemma dotQ_lincomb_right {d r : Nat} (u : Vec d) (c : Fin r → ℚ) (w : Fin r → Vec d) :
    dotQ u (fun j => sumFinQ (fun l : Fin r => c l * w l j)) =
    sumFinQ (fun l : Fin r => c l * dotQ u (w l)) := by
  unfold dotQ
  have h1 : sumFinQ (fun j : Fin d => u j * sumFinQ (fun l : Fin r => c l * w l j)) =
      sumFinQ (fun j : Fin d => sumFinQ (fun l : Fin r => c l * (u j * w l j))) := by
    refine sumFinQ_congr (fun j => ?_)
    rw [← sumFinQ_mul_left]
    refine sumFinQ_congr (fun l => ?_)
    ring
  rw [h1, sumFinQ_comm]
  refine sumFinQ_congr (fun l => ?_)
  exact sumFinQ_mul_left (c l) (fun j => u j * w l j)

/-! ### Section 3: Core lemmas and Proofs of Parts 1–4 -/

private lemma rootJump_sum_ge {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (α : Fin R.numRoots) :
    f α + f (R.negIdx α) ≤
      (rootJump R x f α : ℚ) + (rootJump R x f (R.negIdx α) : ℚ) := by
  unfold rootJump
  rw [dotQ_root_neg]
  have hge := ratCeil_add_ge (f α - dotQ (R.roots α) x) (f (R.negIdx α) - -dotQ (R.roots α) x)
  have hsum : (f α - dotQ (R.roots α) x) + (f (R.negIdx α) - -dotQ (R.roots α) x) =
      f α + f (R.negIdx α) := by ring
  rw [hsum] at hge
  exact hge

private lemma odd_concave_additive {d : Nat} (R : RootSys d) {f₀ : ℚ}
    {f : Fin R.numRoots → ℚ} (hconc : IsConcave R f₀ f)
    (hodd : ∀ α : Fin R.numRoots, f (R.negIdx α) = -f α) :
    ∀ α β γ : Fin R.numRoots,
      (∀ j : Fin d, R.roots α j + R.roots β j = R.roots γ j) →
      f γ = f α + f β := by
  intro α β γ hsum
  have hle : f γ ≤ f α + f β := hconc.2.2 α β γ hsum
  have hnegsum : ∀ j : Fin d, R.roots (R.negIdx α) j + R.roots (R.negIdx β) j =
      R.roots (R.negIdx γ) j := by
    intro j
    rw [R.roots_neg α j, R.roots_neg β j, R.roots_neg γ j, ← hsum j]
    ring
  have hnegle : f (R.negIdx γ) ≤ f (R.negIdx α) + f (R.negIdx β) :=
    hconc.2.2 (R.negIdx α) (R.negIdx β) (R.negIdx γ) hnegsum
  rw [hodd α, hodd β, hodd γ] at hnegle
  have hge : f α + f β ≤ f γ := by
    have h1 : -(f γ) + (f α + f β) ≤ 0 := by
      have : -(f γ) - (-(f α) + -(f β)) ≤ 0 := sub_nonpos.mpr hnegle
      calc
        -(f γ) + (f α + f β) = -(f γ) - (-(f α) + -(f β)) := by ring
        _ ≤ 0 := this
    have h2 : (f α + f β) - f γ ≤ 0 := by
      calc
        (f α + f β) - f γ = -(f γ) + (f α + f β) := by ring
        _ ≤ 0 := h1
    exact sub_nonpos.mp h2
  exact le_antisymm hle hge

private lemma linear_extension_of_odd_additive {d : Nat} (R : RootSys d)
    {f : Fin R.numRoots → ℚ}
    (hodd : ∀ α : Fin R.numRoots, f (R.negIdx α) = -f α)
    (hadd : ∀ α β γ : Fin R.numRoots,
      (∀ j : Fin d, R.roots α j + R.roots β j = R.roots γ j) →
      f γ = f α + f β) :
    ∃ y : Vec d, ∀ α : Fin R.numRoots, f α = dotQ (R.roots α) y := by
  let y : Vec d := fun j => sumFinQ (fun l : Fin R.rank => f (R.simple l) * R.coweight l j)
  refine ⟨y, fun α => ?_⟩
  have hgen := R.generated α
  induction hgen with
  | of_simple k =>
    dsimp [y]
    rw [dotQ_lincomb_right]
    have hcongr : sumFinQ (fun l : Fin R.rank => f (R.simple l) * dotQ (R.roots (R.simple k)) (R.coweight l)) =
        sumFinQ (fun l : Fin R.rank => if k = l then f (R.simple k) else 0) := by
      refine sumFinQ_congr (fun l => ?_)
      rw [R.simple_coweight_dual k l]
      cases decEq k l with
      | isTrue hkl => subst hkl; simp
      | isFalse hkl => simp [hkl]
    rw [hcongr, sumFinQ_single]
  | of_neg _ ih =>
    rename_i β _
    rw [hodd β, ih, dotQ_root_neg]
  | of_add _ _ hsum ih1 ih2 =>
    rename_i α' β' γ' _ _
    have hvec : R.roots γ' = fun j => R.roots α' j + R.roots β' j :=
      funext (fun j => (hsum j).symm)
    rw [hadd α' β' γ' hsum, ih1, ih2, hvec, dotQ_add_left]

private theorem part1_proof : Part1 := by
  intro d R x f₀ f
  constructor
  · intro hconc α
    have h1 : (0 : ℚ) ≤ f α + f (R.negIdx α) := le_trans hconc.1 (hconc.2.1 α)
    have h2 : f α + f (R.negIdx α) ≤
        (rootJump R x f α : ℚ) + (rootJump R x f (R.negIdx α) : ℚ) :=
      rootJump_sum_ge R x f α
    have h3 : (0 : ℚ) ≤ ((rootJump R x f α + rootJump R x f (R.negIdx α) : Int) : ℚ) := by
      push_cast
      exact le_trans h1 h2
    exact_mod_cast h3
  · constructor
    · rintro ⟨_, hred⟩ α
      have hα := hred α
      unfold rootJump at hα
      rw [dotQ_root_neg] at hα
      have hq0 : (ratCeil (0 - dotQ (R.roots α) x) : ℚ) +
          (ratCeil (0 - -dotQ (R.roots α) x) : ℚ) =
          (0 - dotQ (R.roots α) x) + (0 - -dotQ (R.roots α) x) := by
        have hcast : ((ratCeil (0 - dotQ (R.roots α) x) +
            ratCeil (0 - -dotQ (R.roots α) x) : Int) : ℚ) = 0 := by
          exact_mod_cast hα
        push_cast at hcast
        rw [hcast]
        ring
      rcases (ratCeil_add_eq_iff _ _).mp hq0 with ⟨⟨m, hm⟩, _⟩
      refine ⟨-m, ?_⟩
      push_cast
      calc
        dotQ (R.roots α) x = -(0 - dotQ (R.roots α) x) := by ring
        _ = -(m : ℚ) := by rw [hm]
    · intro hhyp
      refine ⟨rfl, fun α => ?_⟩
      rcases hhyp α with ⟨m, hm⟩
      unfold rootJump
      rw [dotQ_root_neg, hm]
      have h1 : (0 : ℚ) - (m : ℚ) = ((-m : Int) : ℚ) := by push_cast; ring
      have h2 : (0 : ℚ) - -(m : ℚ) = (m : ℚ) := by ring
      rw [h1, h2, ratCeil_int, ratCeil_int]
      omega

private theorem part2_proof : Part2 := by
  intro d R x f₀ f hconc
  have heq1 : IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧
      (∀ α : Fin R.numRoots, f (R.negIdx α) = -f α) ∧
      (∀ α : Fin R.numRoots, ∃ m : Int, f α - dotQ (R.roots α) x = (m : ℚ)) := by
    constructor
    · rintro ⟨hf0, hred⟩
      have hodd : ∀ α : Fin R.numRoots, f (R.negIdx α) = -f α := by
        intro α
        have hge : 0 ≤ f α + f (R.negIdx α) := by
          have := hconc.2.1 α
          rw [hf0] at this
          exact this
        have hle : f α + f (R.negIdx α) ≤ 0 := by
          have h1 := rootJump_sum_ge R x f α
          have h2 : ((rootJump R x f α + rootJump R x f (R.negIdx α) : Int) : ℚ) = 0 := by
            exact_mod_cast hred α
          push_cast at h2
          rw [h2] at h1
          exact h1
        have h0 : f α + f (R.negIdx α) = 0 := le_antisymm hle hge
        calc
          f (R.negIdx α) = (f α + f (R.negIdx α)) - f α := by ring
          _ = -f α := by rw [h0]; ring
      have hint : ∀ α : Fin R.numRoots, ∃ m : Int, f α - dotQ (R.roots α) x = (m : ℚ) := by
        intro α
        have hα := hred α
        unfold rootJump at hα
        rw [dotQ_root_neg] at hα
        have hcast : ((ratCeil (f α - dotQ (R.roots α) x) +
            ratCeil (f (R.negIdx α) - -dotQ (R.roots α) x) : Int) : ℚ) = 0 := by
          exact_mod_cast hα
        push_cast at hcast
        have hsum : (f α - dotQ (R.roots α) x) + (f (R.negIdx α) - -dotQ (R.roots α) x) = 0 := by
          rw [hodd α]
          ring
        have heq : (ratCeil (f α - dotQ (R.roots α) x) : ℚ) +
            (ratCeil (f (R.negIdx α) - -dotQ (R.roots α) x) : ℚ) =
            (f α - dotQ (R.roots α) x) + (f (R.negIdx α) - -dotQ (R.roots α) x) := by
          rw [hcast, hsum]
        exact ((ratCeil_add_eq_iff _ _).mp heq).1
      exact ⟨hf0, hodd, hint⟩
    · rintro ⟨hf0, hodd, hint⟩
      refine ⟨hf0, fun α => ?_⟩
      rcases hint α with ⟨m, hm⟩
      unfold rootJump
      rw [dotQ_root_neg, hodd α, hm]
      have hneg : -f α - -dotQ (R.roots α) x = ((-m : Int) : ℚ) := by
        push_cast
        calc
          -f α - -dotQ (R.roots α) x = -(f α - dotQ (R.roots α) x) := by ring
          _ = -(m : ℚ) := by rw [hm]
      rw [hneg, ratCeil_int, ratCeil_int]
      omega
  refine ⟨heq1, ?_⟩
  constructor
  · intro hred
    rcases heq1.mp hred with ⟨hf0, hodd, hint⟩
    have hadd := odd_concave_additive R hconc hodd
    rcases linear_extension_of_odd_additive R hodd hadd with ⟨y, hy⟩
    refine ⟨hf0, y, hy, ?_, ?_⟩
    · intro α
      rcases hint α with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [dotQ_sub_right]
      push_cast
      calc
        dotQ (R.roots α) x - dotQ (R.roots α) y
            = -(f α - dotQ (R.roots α) x) := by rw [hy α]; ring
        _ = -(m : ℚ) := by rw [hm]
    · intro α
      unfold rootJump
      rw [hy α, dotQ_sub_right]
      congr 1
      ring
  · rintro ⟨hf0, y, hy, hhyp, _⟩
    apply heq1.mpr
    refine ⟨hf0, ?_, ?_⟩
    · intro α
      rw [hy (R.negIdx α), hy α, dotQ_root_neg]
    · intro α
      rcases hhyp α with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [hy α]
      rw [dotQ_sub_right] at hm
      push_cast
      calc
        dotQ (R.roots α) y - dotQ (R.roots α) x
            = -(dotQ (R.roots α) x - dotQ (R.roots α) y) := by ring
        _ = -(m : ℚ) := by rw [hm]

private theorem part3_proof : Part3 := by
  intro d R x y f₀ f hconc
  constructor
  · intro hzero
    have hodd : ∀ α : Fin R.numRoots, f (R.negIdx α) = -f α := by
      intro α
      have h := hzero α
      calc
        f (R.negIdx α) = (f α + f (R.negIdx α)) - f α := by ring
        _ = -f α := by rw [h]; ring
    refine ⟨?_, odd_concave_additive R hconc hodd⟩
    intro hpos
    let α₀ : Fin R.numRoots := ⟨0, hpos⟩
    have hle : f₀ ≤ 0 := by
      have := hconc.2.1 α₀
      rw [hzero α₀] at this
      exact this
    exact le_antisymm hle hconc.1
  · constructor
    · refine ⟨hconc.1, ?_, ?_⟩
      · intro α
        dsimp only
        rw [dotQ_root_neg]
        have h1 : (f α + dotQ (R.roots α) y) + (f (R.negIdx α) + -dotQ (R.roots α) y) =
            f α + f (R.negIdx α) := by ring
        rw [h1]
        exact hconc.2.1 α
      · intro α β γ hsum
        dsimp only
        have hvec : R.roots γ = fun j => R.roots α j + R.roots β j :=
          funext (fun j => (hsum j).symm)
        rw [hvec, dotQ_add_left]
        have hle := hconc.2.2 α β γ hsum
        have hdiff : (f γ + (dotQ (R.roots α) y + dotQ (R.roots β) y)) -
            ((f α + dotQ (R.roots α) y) + (f β + dotQ (R.roots β) y)) =
            f γ - (f α + f β) := by ring
        exact sub_nonpos.mp (by rw [hdiff]; exact sub_nonpos.mpr hle)
    · intro α
      unfold rootJump
      rw [dotQ_add_right]
      congr 1
      ring

private theorem part4_proof : Part4 := by
  intro d R x f₀ f
  constructor
  · intro hf0pos hred
    have : f₀ = 0 := hred.1
    rw [this] at hf0pos
    exact lt_irrefl 0 hf0pos
  · rintro ⟨α, hpos⟩ hred
    have hge := rootJump_sum_ge R x f α
    have h0 : ((rootJump R x f α + rootJump R x f (R.negIdx α) : Int) : ℚ) = 0 := by
      exact_mod_cast hred.2 α
    push_cast at h0
    rw [h0] at hge
    exact not_lt_of_ge hge hpos

theorem OMA.solution : type_of% @OMA.S_mo_486863.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
