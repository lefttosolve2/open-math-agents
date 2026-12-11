import OMAStatements.S_mo_269689

open OMA.S_mo_269689

/-! ### Section 1: Constructive `sumFin` and `dot` algebraic lemmas -/

private lemma sumFin_zero (n : Nat) :
    sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih, add_zero]

private lemma sumFin_ones (n : Nat) :
    sumFin (fun _ : Fin n => (1 : Int)) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    ring

private lemma sumFin_comm {d r : Nat} (F : Fin d → Fin r → Int) :
    sumFin (fun j : Fin d => sumFin (fun i : Fin r => F j i)) =
    sumFin (fun i : Fin r => sumFin (fun j : Fin d => F j i)) := by
  induction d with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero r
  | succ d ih =>
    simp only [sumFin]
    rw [ih (fun j i => F j.castSucc i)]
    symm
    exact sumFin_add (fun i => sumFin (fun j : Fin d => F j.castSucc i)) (fun i => F (Fin.last d) i)

private lemma sumFin_nonneg {n : Nat} {f : Fin n → Int}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private lemma sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (h : ∀ i, 0 ≤ f i) (hsum : sumFin f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hsum
    have h1 : 0 ≤ sumFin (fun i : Fin n => f i.castSucc) :=
      sumFin_nonneg (fun i => h i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := h (Fin.last n)
    have hprev : sumFin (fun i : Fin n => f i.castSucc) = 0 := by omega
    have hlast : f (Fin.last n) = 0 := by omega
    intro i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact ih (fun k => h k.castSucc) hprev j

private lemma sumFin_single {n : Nat} (k : Fin n) (v : Int) :
    sumFin (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hzero : sumFin (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [sumFin_congr (g := fun _ : Fin n => (0 : Int))]
        · exact sumFin_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      rw [hzero]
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

private lemma dot_sub_left {d : Nat} (m₁ m₂ u : Lat d) :
    dot (fun j => m₁ j - m₂ j) u = dot m₁ u - dot m₂ u := by
  unfold dot
  rw [← sumFin_sub]
  refine sumFin_congr (fun j => ?_)
  ring

private lemma dot_of_lincomb {d r : Nat} (m v : Lat d) (u : Fin r → Lat d)
    (q : Nat) (w : Fin r → Nat)
    (hlin : ∀ j : Fin d, (q : Int) * v j = sumFin (fun i => (w i : Int) * u i j)) :
    (q : Int) * dot m v = sumFin (fun i => (w i : Int) * dot m (u i)) := by
  unfold dot
  rw [← sumFin_mul_left]
  have h1 : sumFin (fun j : Fin d => (q : Int) * (m j * v j)) =
      sumFin (fun j : Fin d => sumFin (fun i : Fin r => (w i : Int) * (m j * u i j))) := by
    refine sumFin_congr (fun j => ?_)
    have hj := hlin j
    calc
      (q : Int) * (m j * v j) = m j * ((q : Int) * v j) := by ring
      _ = m j * sumFin (fun i => (w i : Int) * u i j) := by rw [hj]
      _ = sumFin (fun i => m j * ((w i : Int) * u i j)) := (sumFin_mul_left (m j) _).symm
      _ = sumFin (fun i => (w i : Int) * (m j * u i j)) := by
        refine sumFin_congr (fun i => ?_)
        ring
  rw [h1, sumFin_comm]
  refine sumFin_congr (fun i => ?_)
  exact sumFin_mul_left (w i : Int) (fun j => m j * u i j)

/-! ### Section 2: Cone membership and Gorenstein positivity lemmas -/

private lemma rayInCone_inCone {d : Nat} {σ : Cone d} {u : Lat d}
    (h : RayInCone σ u) : InCone σ u := by
  rcases h with ⟨k, hk⟩
  refine ⟨1, fun i => if i = k then 1 else 0, by omega, fun j => ?_⟩
  have hsingle : sumFin (fun i : Fin σ.numRays =>
      ((if i = k then (1 : Nat) else 0 : Nat) : Int) * σ.rays i j) =
      sumFin (fun i : Fin σ.numRays => if i = k then σ.rays k j else 0) := by
    refine sumFin_congr (fun i => ?_)
    cases decEq i k with
    | isTrue hik => subst hik; simp
    | isFalse hik => simp [hik]
  rw [hsingle, sumFin_single, hk]
  ring

private lemma rayGen_inCone {d : Nat} (Δ : GorensteinFan d) (ρ : Fin Δ.numRays) :
    InCone (Δ.cones (Δ.rayCone ρ)) (Δ.rayGen ρ) :=
  rayInCone_inCone (Δ.rayInCone ρ)

private lemma isNonzero_of_dot_ne_zero {d : Nat} {m u : Lat d}
    (h : dot m u ≠ 0) : IsNonzero u := by
  induction d with
  | zero =>
    exfalso
    exact h rfl
  | succ d ih =>
    cases decEq (u (Fin.last d)) 0 with
    | isFalse hne => exact ⟨Fin.last d, hne⟩
    | isTrue h0 =>
      have hprev : dot (fun j : Fin d => m j.castSucc) (fun j : Fin d => u j.castSucc) ≠ 0 := by
        intro hzero
        apply h
        unfold dot at hzero ⊢
        simp only [sumFin, h0, mul_zero, add_zero]
        exact hzero
      rcases ih hprev with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private lemma isNonzero_of_dot_eq_one {d : Nat} {m u : Lat d}
    (h : dot m u = 1) : IsNonzero u :=
  isNonzero_of_dot_ne_zero (m := m) (by omega)

private lemma mul_pos_cancel_left {q : Nat} {x : Int}
    (hq : 0 < q) (h : 0 < (q : Int) * x) : 0 < x := by
  cases (inferInstance : Decidable (0 < x)) with
  | isTrue hpos => exact hpos
  | isFalse hle =>
    exfalso
    have hx : x ≤ 0 := by omega
    have hq0 : (0 : Int) ≤ (q : Int) := by omega
    have hmul : (q : Int) * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hq0 hx
    omega

private lemma mul_nonneg_cancel_left {q : Nat} {x : Int}
    (hq : 0 < q) (h : 0 ≤ (q : Int) * x) : 0 ≤ x := by
  cases (inferInstance : Decidable (0 ≤ x)) with
  | isTrue hnn => exact hnn
  | isFalse hlt =>
    exfalso
    have hx : x ≤ -1 := by omega
    have hmul : (q : Int) * x ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hx (by omega)
    have hneg : (q : Int) * (-1) = -(q : Int) := by ring
    omega

private lemma mul_eq_zero_cancel_left {q : Nat} {x : Int}
    (hq : 0 < q) (h : (q : Int) * x = 0) : x = 0 := by
  have h1 : 0 ≤ x := mul_nonneg_cancel_left hq (by omega)
  have h2 : 0 ≤ -x := mul_nonneg_cancel_left hq (by
    calc
      (q : Int) * (-x) = -((q : Int) * x) := by ring
      _ = 0 := by rw [h]; ring
      _ ≥ 0 := by omega)
  omega

private lemma dot_gorenstein_pos {d : Nat} {σ : Cone d} {m v : Lat d}
    (hm : IsGorensteinDatum σ m) (hv : InCone σ v) (hnz : IsNonzero v) :
    1 ≤ dot m v := by
  rcases hv with ⟨q, w, hq, hlin⟩
  have hmul : (q : Int) * dot m v = sumFin (fun i => (w i : Int)) := by
    rw [dot_of_lincomb m v σ.rays q w hlin]
    refine sumFin_congr (fun i => ?_)
    rw [hm i]
    ring
  have hnonneg : 0 ≤ sumFin (fun i => (w i : Int)) :=
    sumFin_nonneg (fun i => Int.natCast_nonneg (w i))
  have hne : sumFin (fun i => (w i : Int)) ≠ 0 := by
    intro hsum0
    have hw0 : ∀ i, (w i : Int) = 0 :=
      sumFin_eq_zero_of_nonneg (fun i => Int.natCast_nonneg (w i)) hsum0
    rcases hnz with ⟨j, hj⟩
    have hqv : (q : Int) * v j = 0 := by
      rw [hlin j]
      rw [sumFin_congr (g := fun _ : Fin σ.numRays => (0 : Int))]
      · exact sumFin_zero σ.numRays
      · intro i
        rw [hw0 i]
        ring
    exact hj (mul_eq_zero_cancel_left hq hqv)
  have hpos : 0 < (q : Int) * dot m v := by omega
  have hdotpos : 0 < dot m v := mul_pos_cancel_left hq hpos
  omega

private lemma relCanCoeff_eq_dot_sub_one {d : Nat} (Δ Δ' : GorensteinFan d)
    (φ : FanRefinement Δ Δ') (ρ' : Fin Δ'.numRays) (c : Fin Δ.numCones)
    (hc : InCone (Δ.cones c) (Δ'.rayGen ρ')) :
    relCanCoeff φ ρ' = dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1 := by
  unfold relCanCoeff pullbackCanCoeff
  have hbase : InCone (Δ.cones (φ.coneMap (Δ'.rayCone ρ'))) (Δ'.rayGen ρ') :=
    φ.refines (Δ'.rayCone ρ') (Δ'.rayGen ρ') (rayGen_inCone Δ' ρ')
  have hcomp := Δ.compatible (φ.coneMap (Δ'.rayCone ρ')) c (Δ'.rayGen ρ') hbase hc
  rw [hcomp]
  ring

private lemma dot_relCanCartierDatum_nonneg {d : Nat} (Δ Δ' : GorensteinFan d)
    (φ : FanRefinement Δ Δ') (c' : Fin Δ'.numCones) (v : Lat d)
    (hv : InCone (Δ'.cones c') v) :
    0 ≤ dot (relCanCartierDatum φ c') v := by
  rcases hv with ⟨q, w, hq, hlin⟩
  have hmul : (q : Int) * dot (relCanCartierDatum φ c') v =
      sumFin (fun i => (w i : Int) * dot (relCanCartierDatum φ c') ((Δ'.cones c').rays i)) :=
    dot_of_lincomb (relCanCartierDatum φ c') v (Δ'.cones c').rays q w hlin
  have hsum_nonneg : 0 ≤ sumFin (fun i =>
      (w i : Int) * dot (relCanCartierDatum φ c') ((Δ'.cones c').rays i)) := by
    refine sumFin_nonneg (fun i => ?_)
    have hray_in_c' : InCone (Δ'.cones c') ((Δ'.cones c').rays i) :=
      rayInCone_inCone ⟨i, rfl⟩
    have hray_in_phi : InCone (Δ.cones (φ.coneMap c')) ((Δ'.cones c').rays i) :=
      φ.refines c' ((Δ'.cones c').rays i) hray_in_c'
    have hray_nz : IsNonzero ((Δ'.cones c').rays i) :=
      isNonzero_of_dot_eq_one (Δ'.gorenstein c' i)
    have hge1 : 1 ≤ dot (Δ.antiCanDatum (φ.coneMap c')) ((Δ'.cones c').rays i) :=
      dot_gorenstein_pos (Δ.gorenstein (φ.coneMap c')) hray_in_phi hray_nz
    have hdatum_nonneg : 0 ≤ dot (relCanCartierDatum φ c') ((Δ'.cones c').rays i) := by
      unfold relCanCartierDatum
      rw [dot_sub_left, Δ'.gorenstein c' i]
      omega
    exact Int.mul_nonneg (Int.natCast_nonneg (w i)) hdatum_nonneg
  exact mul_nonneg_cancel_left hq (by rw [hmul]; exact hsum_nonneg)

/-! ### Section 3: Proofs of Parts 1–4 -/

private theorem part1_proof : Part1 := by
  intro d Δ Δ' φ ρ' c hc
  have hmain := relCanCoeff_eq_dot_sub_one Δ Δ' φ ρ' c hc
  refine ⟨hmain, ?_, ?_⟩
  · intro q w hq hlin
    have hdot : (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') =
        sumFin (fun i => (w i : Int)) := by
      rw [dot_of_lincomb (Δ.antiCanDatum c) (Δ'.rayGen ρ') (Δ.cones c).rays q w hlin]
      refine sumFin_congr (fun i => ?_)
      rw [Δ.gorenstein c i]
      ring
    constructor
    · rw [hmain]
      calc
        (q : Int) * (dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1 + 1)
            = (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') := by ring
        _ = sumFin (fun i => (w i : Int)) := hdot
    · rw [hmain]
      calc
        (q : Int) * (dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1)
            = (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - (q : Int) := by ring
        _ = sumFin (fun i => (w i : Int)) - (q : Int) := by rw [hdot]
  · intro hbary
    have hlin : ∀ j : Fin d, ((1 : Nat) : Int) * Δ'.rayGen ρ' j =
        sumFin (fun i => ((1 : Nat) : Int) * (Δ.cones c).rays i j) := by
      intro j
      rw [hbary j]
      simp only [Nat.cast_one, one_mul]
    have hdot : ((1 : Nat) : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') =
        sumFin (fun _ : Fin (Δ.cones c).numRays => (1 : Int)) := by
      rw [dot_of_lincomb (Δ.antiCanDatum c) (Δ'.rayGen ρ') (Δ.cones c).rays 1 (fun _ => 1) hlin]
      refine sumFin_congr (fun i => ?_)
      rw [Δ.gorenstein c i]
      ring
    rw [sumFin_ones] at hdot
    simp only [Nat.cast_one, one_mul] at hdot
    rw [hmain, hdot]

private theorem part2_proof : Part2 := by
  intro d Δ Δ' φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ' ρ heq
    have hmem : InCone (Δ.cones (Δ.rayCone ρ)) (Δ'.rayGen ρ') := by
      rw [heq]
      exact rayGen_inCone Δ ρ
    have hmain := relCanCoeff_eq_dot_sub_one Δ Δ' φ ρ' (Δ.rayCone ρ) hmem
    rcases Δ.rayInCone ρ with ⟨i, hi⟩
    have h1 : dot (Δ.antiCanDatum (Δ.rayCone ρ)) (Δ'.rayGen ρ') = 1 := by
      rw [heq, ← hi]
      exact Δ.gorenstein (Δ.rayCone ρ) i
    rw [hmain, h1]
    ring
  · intro ρ'
    have hbase : InCone (Δ.cones (φ.coneMap (Δ'.rayCone ρ'))) (Δ'.rayGen ρ') :=
      φ.refines (Δ'.rayCone ρ') (Δ'.rayGen ρ') (rayGen_inCone Δ' ρ')
    have hmain := relCanCoeff_eq_dot_sub_one Δ Δ' φ ρ' (φ.coneMap (Δ'.rayCone ρ')) hbase
    have hge1 : 1 ≤ dot (Δ.antiCanDatum (φ.coneMap (Δ'.rayCone ρ'))) (Δ'.rayGen ρ') :=
      dot_gorenstein_pos (Δ.gorenstein (φ.coneMap (Δ'.rayCone ρ'))) hbase (Δ'.rayNonzero ρ')
    omega
  · intro c' ρ' hray
    have hmem_c' : InCone (Δ'.cones c') (Δ'.rayGen ρ') := rayInCone_inCone hray
    have hmem_phi : InCone (Δ.cones (φ.coneMap c')) (Δ'.rayGen ρ') :=
      φ.refines c' (Δ'.rayGen ρ') hmem_c'
    have hmain := relCanCoeff_eq_dot_sub_one Δ Δ' φ ρ' (φ.coneMap c') hmem_phi
    rcases hray with ⟨i, hi⟩
    have hdot' : dot (Δ'.antiCanDatum c') (Δ'.rayGen ρ') = 1 := by
      rw [← hi]
      exact Δ'.gorenstein c' i
    unfold relCanCartierDatum
    rw [dot_sub_left, hdot', hmain]
  · intro c₁' c₂' v hv₁ hv₂
    unfold relCanCartierDatum
    rw [dot_sub_left, dot_sub_left]
    have h1 := Δ.compatible (φ.coneMap c₁') (φ.coneMap c₂') v
      (φ.refines c₁' v hv₁) (φ.refines c₂' v hv₂)
    have h2 := Δ'.compatible c₁' c₂' v hv₁ hv₂
    rw [h1, h2]

private theorem part3_proof : Part3 := by
  intro d Δ Δ' φ ρ' c hc
  have hmain := relCanCoeff_eq_dot_sub_one Δ Δ' φ ρ' c hc
  constructor
  · constructor
    · intro h0; omega
    · intro h1; omega
  · constructor
    · intro h0
      rcases hc with ⟨q, w, hq, hlin⟩
      have hdot : (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') =
          sumFin (fun i => (w i : Int)) := by
        rw [dot_of_lincomb (Δ.antiCanDatum c) (Δ'.rayGen ρ') (Δ.cones c).rays q w hlin]
        refine sumFin_congr (fun i => ?_)
        rw [Δ.gorenstein c i]
        ring
      have h1 : dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') = 1 := by omega
      refine ⟨q, w, hq, ?_, hlin⟩
      rw [← hdot, h1]
      ring
    · intro hconv
      rcases hconv with ⟨q, w, hq, hqsum, hlin⟩
      have hdot : (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') =
          sumFin (fun i => (w i : Int)) := by
        rw [dot_of_lincomb (Δ.antiCanDatum c) (Δ'.rayGen ρ') (Δ.cones c).rays q w hlin]
        refine sumFin_congr (fun i => ?_)
        rw [Δ.gorenstein c i]
        ring
      have hq0 : (q : Int) * relCanCoeff φ ρ' = 0 := by
        rw [hmain]
        calc
          (q : Int) * (dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1)
              = (q : Int) * dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - (q : Int) := by ring
          _ = sumFin (fun i => (w i : Int)) - (q : Int) := by rw [hdot]
          _ = 0 := by rw [← hqsum]; ring
      exact mul_eq_zero_cancel_left hq hq0

private theorem part4_proof : Part4 := by
  intro d Δ Δ' Δ'' φ₁ φ₂ ρ''
  have hadd : relCanCoeff (φ₁.comp φ₂) ρ'' =
      relCanCoeff φ₂ ρ'' +
      dot (relCanCartierDatum φ₁ (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'') := by
    unfold relCanCoeff pullbackCanCoeff FanRefinement.comp relCanCartierDatum
    rw [dot_sub_left]
    ring
  have hmem' : InCone (Δ'.cones (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'') :=
    φ₂.refines (Δ''.rayCone ρ'') (Δ''.rayGen ρ'') (rayGen_inCone Δ'' ρ'')
  have hmono : relCanCoeff φ₂ ρ'' ≤ relCanCoeff (φ₁.comp φ₂) ρ'' := by
    have hnn := dot_relCanCartierDatum_nonneg Δ Δ' φ₁ (φ₂.coneMap (Δ''.rayCone ρ''))
      (Δ''.rayGen ρ'') hmem'
    omega
  refine ⟨hadd, hmono, ?_⟩
  intro c' q w rayIdx hq hrayIdx hlin
  have hmem_c' : InCone (Δ'.cones c') (Δ''.rayGen ρ'') := ⟨q, w, hq, hlin⟩
  have hcompat : dot (relCanCartierDatum φ₁ (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'') =
      dot (relCanCartierDatum φ₁ c') (Δ''.rayGen ρ'') :=
    (part2_proof Δ Δ' φ₁).2.2.2 (φ₂.coneMap (Δ''.rayCone ρ'')) c' (Δ''.rayGen ρ'') hmem' hmem_c'
  have hlin_dot : (q : Int) * dot (relCanCartierDatum φ₁ c') (Δ''.rayGen ρ'') =
      sumFin (fun i => (w i : Int) * relCanCoeff φ₁ (rayIdx i)) := by
    rw [dot_of_lincomb (relCanCartierDatum φ₁ c') (Δ''.rayGen ρ'') (Δ'.cones c').rays q w hlin]
    refine sumFin_congr (fun i => ?_)
    have hray_in : RayInCone (Δ'.cones c') (Δ'.rayGen (rayIdx i)) := ⟨i, (hrayIdx i).symm⟩
    have heval := (part2_proof Δ Δ' φ₁).2.2.1 c' (rayIdx i) hray_in
    rw [← hrayIdx i, heval]
  calc
    (q : Int) * relCanCoeff (φ₁.comp φ₂) ρ''
        = (q : Int) * (relCanCoeff φ₂ ρ'' +
            dot (relCanCartierDatum φ₁ (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'')) := by
          rw [hadd]
    _ = (q : Int) * relCanCoeff φ₂ ρ'' +
        (q : Int) * dot (relCanCartierDatum φ₁ c') (Δ''.rayGen ρ'') := by
          rw [hcompat]
          ring
    _ = (q : Int) * relCanCoeff φ₂ ρ'' +
        sumFin (fun i => (w i : Int) * relCanCoeff φ₁ (rayIdx i)) := by
          rw [hlin_dot]

theorem OMA.solution : type_of% @OMA.S_mo_269689.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
