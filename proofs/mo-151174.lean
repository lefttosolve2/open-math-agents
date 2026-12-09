import OMAStatements.S_mo_151174

namespace OMA.S_mo_151174_Proof

open OMA.S_mo_151174

private def localLaw (a : ℝ) (u v : Vel) : Prop :=
  v.y = -u.y ∧
  v.x + v.spin = -(u.x + u.spin) ∧
  a * v.spin - v.x = a * u.spin - u.x

private lemma frame_fromFrame (s : Wall) (v : Vel) : frame s (fromFrame s v) = v := by
  cases s <;> cases v <;> simp [frame, fromFrame, tang, normal]

private lemma fromFrame_frame (s : Wall) (u : Vel) : fromFrame s (frame s u) = u := by
  cases s <;> cases u <;> simp [frame, fromFrame, tang, normal]

private lemma law_iff_localLaw (a : ℝ) (s : Wall) (u v : Vel) :
    law a s u v ↔ localLaw a (frame s u) (frame s v) := by
  rfl

private lemma localLaw_iff_localImpact {a : ℝ} (ha : 0 < a) (u v : Vel) :
    localLaw a u v ↔ v = localImpact a u := by
  have ha1 : (1 : ℝ) + a ≠ 0 := by linarith
  rcases u with ⟨ux, uy, us⟩
  rcases v with ⟨vx, vy, vs⟩
  simp only [localLaw, localImpact, Vel.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, ?_⟩
    · rw [eq_div_iff ha1]
      nlinarith
    · rw [eq_div_iff ha1]
      nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · field_simp [ha1]
      ring
    · field_simp [ha1]
      ring

private lemma law_iff_impact {a : ℝ} (ha : 0 < a) (s : Wall) (u v : Vel) :
    law a s u v ↔ v = impact a s u := by
  rw [law_iff_localLaw, localLaw_iff_localImpact ha]
  constructor
  · intro h
    have h' := congrArg (fromFrame s) h
    simpa [fromFrame_frame, impact] using h'
  · intro h
    subst h
    simp [impact, frame_fromFrame]

private lemma energy_frame (a : ℝ) (s : Wall) (u : Vel) : energy a (frame s u) = energy a u := by
  cases s <;> simp [energy, frame, tang, normal] <;> ring

private lemma energy_fromFrame (a : ℝ) (s : Wall) (v : Vel) :
    energy a (fromFrame s v) = energy a v := by
  cases s <;> simp [energy, fromFrame] <;> ring

private lemma energy_impact {a : ℝ} (ha : 0 < a) (s : Wall) (u : Vel) :
    energy a (impact a s u) = energy a u := by
  have ha1 : (1 : ℝ) + a ≠ 0 := by linarith
  rw [impact, energy_fromFrame, ← energy_frame a s u]
  rcases frame s u with ⟨ux, uy, us⟩
  simp only [energy, localImpact]
  field_simp [ha1]
  ring

private lemma impact_involutive {a : ℝ} (ha : 0 < a) (s : Wall) (u : Vel) :
    impact a s (impact a s u) = u := by
  have ha1 : (1 : ℝ) + a ≠ 0 := by linarith
  have hloc : localImpact a (localImpact a (frame s u)) = frame s u := by
    rcases frame s u with ⟨ux, uy, us⟩
    simp only [localImpact, Vel.mk.injEq]
    refine ⟨?_, by ring, ?_⟩
    · field_simp [ha1]
      ring
    · field_simp [ha1]
      ring
  simp [impact, frame_fromFrame, hloc, fromFrame_frame]

private lemma flight_inside {a : ℝ} {P Q : Hit} {t : ℝ} (hfl : flight a P Q t) :
    ∀ r : ℝ, 0 < r → r < t → inside (P.x + r * Q.v.x) (P.y + r * Q.v.y) := by
  rcases hfl with ⟨hP, hQ, hne, -, ht, hQx, hQy⟩
  intro r hr hrt
  have htr : 0 < t - r := by linarith
  have hx_eq : t * (P.x + r * Q.v.x) = (t - r) * P.x + r * Q.x := by
    rw [hQx]
    ring
  have hy_eq : t * (P.y + r * Q.v.y) = (t - r) * P.y + r * Q.y := by
    rw [hQy]
    ring
  have hcoord : ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → 0 ≤ x₂ → x₂ ≤ 1 →
      (0 < x₁ ∨ 0 < x₂) → (x₁ < 1 ∨ x₂ < 1) →
      0 < (t - r) * x₁ + r * x₂ ∧ (t - r) * x₁ + r * x₂ < t := by
    intro x₁ x₂ h10 h11 h20 h21 hpos hlt
    constructor
    · rcases hpos with h | h <;> nlinarith
    · rcases hlt with h | h <;> nlinarith
  have hbounds : (0 < (t - r) * P.x + r * Q.x ∧ (t - r) * P.x + r * Q.x < t) ∧
      (0 < (t - r) * P.y + r * Q.y ∧ (t - r) * P.y + r * Q.y < t) := by
    rcases P with ⟨pw, px, py, pv⟩
    rcases Q with ⟨qw, qx, qy, qv⟩
    dsimp only at hP hQ hne ⊢
    cases pw <;> cases qw <;> simp only [onWall, ne_eq, not_true_eq_false] at hP hQ hne
    all_goals
      try contradiction
      refine ⟨hcoord px qx ?_ ?_ ?_ ?_ ?_ ?_, hcoord py qy ?_ ?_ ?_ ?_ ?_ ?_⟩
      all_goals
        first
        | linarith
        | left; linarith
        | right; linarith
  rcases hbounds with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma onWall_not_inside {s : Wall} {x y : ℝ} (hw : onWall s x y) : ¬ inside x y := by
  intro ⟨hx0, hx1, hy0, hy1⟩
  cases s <;> simp only [onWall] at hw <;> linarith

private lemma onWall_unique {s₁ s₂ : Wall} {x y : ℝ}
    (h1 : onWall s₁ x y) (h2 : onWall s₂ x y) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp only [onWall] at h1 h2 <;> first | rfl | linarith

private lemma flight_time_le {a : ℝ} {P Q R : Hit} {t u : ℝ}
    (h1 : flight a P Q t) (h2 : flight a P R u) : t ≤ u := by
  by_contra hlt
  push Not at hlt
  have hins := flight_inside h1 u h2.2.2.2.2.1 hlt
  have hv : Q.v = R.v := by rw [h1.2.2.2.1, h2.2.2.2.1]
  have hx : P.x + u * Q.v.x = R.x := by rw [hv, h2.2.2.2.2.2.1]
  have hy : P.y + u * Q.v.y = R.y := by rw [hv, h2.2.2.2.2.2.2]
  rw [hx, hy] at hins
  exact onWall_not_inside h2.2.1 hins

private lemma flight_unique {a : ℝ} {P Q R : Hit} {t u : ℝ}
    (h1 : flight a P Q t) (h2 : flight a P R u) : t = u ∧ Q = R := by
  have htu : t = u := le_antisymm (flight_time_le h1 h2) (flight_time_le h2 h1)
  subst htu
  have hv : Q.v = R.v := by rw [h1.2.2.2.1, h2.2.2.2.1]
  have hx : Q.x = R.x := by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hv]
  have hy : Q.y = R.y := by rw [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, hv]
  have hw : Q.wall = R.wall := onWall_unique h1.2.1 (by rw [hx, hy]; exact h2.2.1)
  rcases Q with ⟨qw, qx, qy, qv⟩
  rcases R with ⟨rw_, rx, ry, rv⟩
  dsimp only at hv hx hy hw
  subst hw; subst hx; subst hy; subst hv
  exact ⟨rfl, rfl⟩

private lemma tang_neg (s : Wall) (x y : ℝ) : tang s (-x) (-y) = -tang s x y := by
  cases s <;> simp [tang]

private lemma normal_neg (s : Wall) (x y : ℝ) : normal s (-x) (-y) = -normal s x y := by
  cases s <;> simp [normal]

private lemma normal_flight_ne_zero {a : ℝ} {P Q : Hit} {t : ℝ}
    (hfl : flight a P Q t) : normal Q.wall Q.v.x Q.v.y ≠ 0 := by
  rcases hfl with ⟨hP, hQ, hne, -, ht, hQx, hQy⟩
  intro h0
  rcases P with ⟨pw, px, py, pv⟩
  rcases Q with ⟨qw, qx, qy, qv⟩
  dsimp only at hP hQ hne hQx hQy h0
  cases qw <;> simp only [normal, onWall] at h0 hQ
  · have hpy : py = 0 := by nlinarith
    cases pw <;> simp only [onWall] at hP <;> first | exact hne rfl | linarith
  · have hpx : px = 1 := by nlinarith
    cases pw <;> simp only [onWall] at hP <;> first | exact hne rfl | linarith
  · have hpy : py = 1 := by nlinarith
    cases pw <;> simp only [onWall] at hP <;> first | exact hne rfl | linarith
  · have hpx : px = 0 := by nlinarith
    cases pw <;> simp only [onWall] at hP <;> first | exact hne rfl | linarith

private lemma two_cycle_iff {a : ℝ} (ha : 0 < a) (P Q : Hit) :
    (step a P Q ∧ step a Q P) ↔
      onWall P.wall P.x P.y ∧ onWall Q.wall Q.x Q.y ∧ P.wall ≠ Q.wall ∧
      Q.v = rev P.v ∧ tang P.wall P.v.x P.v.y = a * P.v.spin ∧
      tang Q.wall P.v.x P.v.y = a * P.v.spin ∧
      ∃ t : ℝ, 0 < t ∧ P.x = Q.x + t * P.v.x ∧ P.y = Q.y + t * P.v.y := by
  constructor
  · rintro ⟨⟨t₁, hPQ⟩, ⟨t₂, hQP⟩⟩
    have hnorm_ne : normal Q.wall Q.v.x Q.v.y ≠ 0 := normal_flight_ne_zero hPQ
    rcases hPQ with ⟨hPw, hQw, hne, hQv, ht₁, hQx, hQy⟩
    rcases hQP with ⟨-, -, -, hPv, ht₂, hPx, hPy⟩
    have hlawP : law a P.wall P.v Q.v := (law_iff_impact ha P.wall P.v Q.v).2 hQv
    have hlawQ : law a Q.wall Q.v P.v := (law_iff_impact ha Q.wall Q.v P.v).2 hPv
    have hsumx : t₁ * Q.v.x + t₂ * P.v.x = 0 := by linarith
    have hsumy : t₁ * Q.v.y + t₂ * P.v.y = 0 := by linarith
    have hsum_norm : t₁ * normal Q.wall Q.v.x Q.v.y + t₂ * normal Q.wall P.v.x P.v.y = 0 := by
      cases Q.wall <;> simp only [normal] <;> linarith
    have hnormQ : normal Q.wall P.v.x P.v.y = -normal Q.wall Q.v.x Q.v.y := hlawQ.1
    have ht_eq : t₁ = t₂ := by
      have hfac : (t₁ - t₂) * normal Q.wall Q.v.x Q.v.y = 0 := by
        rw [hnormQ] at hsum_norm
        linarith
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · exact absurd h hnorm_ne
    have hvx : Q.v.x = -P.v.x := by
      rw [← ht_eq] at hsumx
      have : t₁ * (Q.v.x + P.v.x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    have hvy : Q.v.y = -P.v.y := by
      rw [← ht_eq] at hsumy
      have : t₁ * (Q.v.y + P.v.y) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    have htangP : tang P.wall Q.v.x Q.v.y = -tang P.wall P.v.x P.v.y := by
      rw [hvx, hvy, tang_neg]
    have htangQ : tang Q.wall Q.v.x Q.v.y = -tang Q.wall P.v.x P.v.y := by
      rw [hvx, hvy, tang_neg]
    have hvs : Q.v.spin = -P.v.spin := by
      have h := hlawP.2.1
      rw [htangP] at h
      linarith
    have hQrev : Q.v = rev P.v := by
      cases Qv_eq : Q.v with
      | mk qx qy qs =>
        simp only [Qv_eq] at hvx hvy hvs
        simp [rev, hvx, hvy, hvs]
    have htP_eq : tang P.wall P.v.x P.v.y = a * P.v.spin := by
      have h := hlawP.2.2
      rw [htangP, hvs] at h
      linarith
    have htQ_eq : tang Q.wall P.v.x P.v.y = a * P.v.spin := by
      have h := hlawQ.2.2
      rw [htangQ, hvs] at h
      linarith
    exact ⟨hPw, hQw, hne, hQrev, htP_eq, htQ_eq, t₂, ht₂, hPx, hPy⟩
  · rintro ⟨hPw, hQw, hne, hQrev, htP, htQ, t, ht, hPx, hPy⟩
    have hQv : Q.v = impact a P.wall P.v := by
      rw [← law_iff_impact ha, hQrev]
      refine ⟨?_, ?_, ?_⟩
      · simp [rev, normal_neg]
      · simp [rev, tang_neg]
        ring
      · simp [rev, tang_neg]
        linarith
    have hPv : P.v = impact a Q.wall Q.v := by
      rw [← law_iff_impact ha, hQrev]
      refine ⟨?_, ?_, ?_⟩
      · simp [rev, normal_neg]
      · simp [rev, tang_neg]
        ring
      · simp [rev, tang_neg]
        linarith
    refine ⟨⟨t, hPw, hQw, hne, hQv, ht, ?_, ?_⟩, ⟨t, hQw, hPw, hne.symm, hPv, ht, hPx, hPy⟩⟩
    · rw [hQrev]; simp [rev]; linarith
    · rw [hQrev]; simp [rev]; linarith

private lemma two_cycle_geometry {a : ℝ} (ha : 0 < a) {P Q : Hit}
    (h : step a P Q ∧ step a Q P) :
    (Q.wall = opposite P.wall → P.v.spin = 0 ∧ tang P.wall P.v.x P.v.y = 0) ∧
    (Q.wall ≠ opposite P.wall → |P.v.x| = |P.v.y|) := by
  rcases (two_cycle_iff ha P Q).1 h with ⟨-, -, hne, -, htP, htQ, -⟩
  constructor
  · intro hopp
    have htang_opp : tang (opposite P.wall) P.v.x P.v.y = -tang P.wall P.v.x P.v.y := by
      cases P.wall <;> simp [opposite, tang]
    rw [hopp, htang_opp] at htQ
    have htang0 : tang P.wall P.v.x P.v.y = 0 := by linarith
    have hspin0 : P.v.spin = 0 := by nlinarith
    exact ⟨hspin0, htang0⟩
  · intro hnopp
    have hteq : tang P.wall P.v.x P.v.y = tang Q.wall P.v.x P.v.y := by linarith
    have hxy : P.v.x = P.v.y ∨ P.v.x = -P.v.y := by
      cases hp : P.wall <;> cases hq : Q.wall <;>
        simp only [hp, hq, opposite, tang, ne_eq, not_true_eq_false] at hne hnopp hteq
      all_goals
        first
        | (left; linarith)
        | (right; linarith)
    rcases hxy with hxy | hxy
    · rw [hxy]
    · rw [hxy, abs_neg]

private lemma families_prop {a : ℝ} (ha : 0 < a) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (step a (adjacentA a z) (adjacentB a z) ∧ step a (adjacentB a z) (adjacentA a z)) ∧
    (step a (axialA z) (axialB z) ∧ step a (axialB z) (axialA z)) := by
  have ha0 : a ≠ 0 := ha.ne'
  constructor
  · rw [two_cycle_iff ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, 1 - z, by linarith, ?_, ?_⟩
    · simp [adjacentA, onWall, hz0, hz1]
    · simp [adjacentB, onWall]; constructor <;> linarith
    · simp [adjacentA, adjacentB]
    · simp [adjacentA, adjacentB, rev]; ring
    · simp [adjacentA, tang]; field_simp [ha0]
    · simp [adjacentA, adjacentB, tang]; field_simp [ha0]
    · simp [adjacentA, adjacentB]
    · simp [adjacentA, adjacentB]
  · rw [two_cycle_iff ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, 1, by norm_num, ?_, ?_⟩
    · simp [axialA, onWall, hz0, hz1]
    · simp [axialB, onWall, hz0, hz1]
    · simp [axialA, axialB]
    · simp [axialA, axialB, rev]
    · simp [axialA, tang]
    · simp [axialA, axialB, tang]
    · simp [axialA, axialB]
    · simp [axialA, axialB]

private lemma diamond_prop {a : ℝ} (ha : 0 < a) (i : ℕ) :
    flight a (diamond i) (diamond (i + 1)) (1 / 2) ∧ diamond (i + 4) = diamond i := by
  have ha1 : (1 : ℝ) + a ≠ 0 := by linarith
  constructor
  · have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (i + 1) % 4 = 1 := by omega
      simp only [diamond, h, h1, flight, onWall, impact, fromFrame, localImpact, frame, tang,
        normal, Vel.mk.injEq]
      refine ⟨by norm_num, by norm_num, by decide, ⟨?_, by norm_num, ?_⟩, by norm_num,
        by norm_num, by norm_num⟩ <;> field_simp [ha1] <;> ring
    · have h1 : (i + 1) % 4 = 2 := by omega
      simp only [diamond, h, h1, flight, onWall, impact, fromFrame, localImpact, frame, tang,
        normal, Vel.mk.injEq]
      refine ⟨by norm_num, by norm_num, by decide, ⟨by norm_num, ?_, ?_⟩, by norm_num,
        by norm_num, by norm_num⟩ <;> field_simp [ha1] <;> ring
    · have h1 : (i + 1) % 4 = 3 := by omega
      simp only [diamond, h, h1, flight, onWall, impact, fromFrame, localImpact, frame, tang,
        normal, Vel.mk.injEq]
      refine ⟨by norm_num, by norm_num, by decide, ⟨?_, by norm_num, ?_⟩, by norm_num,
        by norm_num, by norm_num⟩ <;> field_simp [ha1] <;> ring
    · have h1 : (i + 1) % 4 = 0 := by omega
      simp only [diamond, h, h1, flight, onWall, impact, fromFrame, localImpact, frame, tang,
        normal, Vel.mk.injEq]
      refine ⟨by norm_num, by norm_num, by decide, ⟨by norm_num, ?_, ?_⟩, by norm_num,
        by norm_num, by norm_num⟩ <;> field_simp [ha1] <;> ring
  · simp [diamond, Nat.add_mod_right]

private lemma example_flights (k : ℕ) (hk : k < 6) :
    flight (2 / 5) (exampleHit k) (exampleHit (k + 1)) (exampleTime k) := by
  interval_cases k <;>
    simp only [flight, exampleHit, exampleTime, onWall, impact, fromFrame, localImpact, frame,
      tang, normal, Vel.mk.injEq, ne_eq, reduceCtorEq, not_false_eq_true, true_and] <;>
    norm_num

private lemma example_orbit (h : ℕ → Hit) (h0 : h 0 = exampleHit 0)
    (hstep : ∀ i, i < 6 → step (2 / 5) (h i) (h (i + 1))) :
    (h 6).x = 231798 / 604895 ∧ (h 6).v.spin = -1300 / 117649 ∧ h 6 ≠ h 0 := by
  have hmatch : ∀ n ≤ 6, h n = exampleHit n := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      rcases hstep m (by omega) with ⟨t, hfl⟩
      rw [hprev] at hfl
      have huniq := (flight_unique hfl (example_flights m (by omega))).2
      exact huniq
  have h6 : h 6 = exampleHit 6 := hmatch 6 le_rfl
  refine ⟨by rw [h6]; rfl, by rw [h6]; rfl, ?_⟩
  intro heq
  have hx := congrArg Hit.x heq
  rw [h6, h0] at hx
  dsimp [exampleHit] at hx
  norm_num at hx

private def intTang (s : Wall) (x y : ℤ) : ℤ :=
  match s with | .bottom => x | .right => y | .top => -x | .left => -y

private def intNormal (s : Wall) (x y : ℤ) : ℤ :=
  match s with | .bottom => y | .right => -x | .top => -y | .left => x

private def intFrame (s : Wall) (u : IntVel) : IntVel :=
  ⟨intTang s u.x u.y, intNormal s u.x u.y, u.spin⟩

private def intFromFrame (s : Wall) (v : IntVel) : IntVel :=
  match s with
  | .bottom => v
  | .right => ⟨-v.y, v.x, v.spin⟩
  | .top => ⟨-v.x, -v.y, v.spin⟩
  | .left => ⟨v.y, -v.x, v.spin⟩

private def intLocalImpact (u : IntVel) : IntVel :=
  ⟨3 * u.x - 4 * u.spin, -7 * u.y, -10 * u.x - 3 * u.spin⟩

private def intImpact (s : Wall) (u : IntVel) : IntVel :=
  intFromFrame s (intLocalImpact (intFrame s u))

private lemma impact_decoded (n : ℕ) (s : Wall) (u : IntVel) :
    impact (2 / 5) s (decoded n u) = decoded (n + 1) (intImpact s u) := by
  have h7 : (7 : ℝ) ^ n ≠ 0 := by positivity
  cases s <;> rcases u with ⟨ux, uy, us⟩ <;>
    simp only [impact, fromFrame, localImpact, frame, tang, normal, decoded,
      intImpact, intFromFrame, intLocalImpact, intFrame, intTang, intNormal,
      Vel.mk.injEq, pow_succ] <;>
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> field_simp [h7] <;> ring

private lemma not_dvd_spin_intImpact (s : Wall) (u : IntVel)
    (hc : ¬ (7 : ℤ) ∣ contact s u) : ¬ (7 : ℤ) ∣ (intImpact s u).spin := by
  cases s <;> rcases u with ⟨ux, uy, us⟩ <;>
    simp only [contact, intImpact, intFromFrame, intLocalImpact, intFrame, intTang, intNormal] at hc ⊢ <;>
    omega

private lemma not_dvd_contact_intImpact (s s' : Wall) (hne : s ≠ s') (u : IntVel)
    (hc : ¬ (7 : ℤ) ∣ contact s u) : ¬ (7 : ℤ) ∣ contact s' (intImpact s u) := by
  cases s <;> cases s' <;> rcases u with ⟨ux, uy, us⟩ <;>
    simp only [contact, intImpact, intFromFrame, intLocalImpact, intFrame, intTang, intNormal,
      ne_eq, not_true_eq_false] at hne hc ⊢ <;>
    first | contradiction | omega

private lemma spin_nonrepeating (k : ℕ) (h : ℕ → Hit) (u : IntVel)
    (hv0 : (h 0).v = decoded 0 u) (hc0 : ¬ (7 : ℤ) ∣ contact (h 0).wall u)
    (hstep : ∀ i, i < k → step (2 / 5) (h i) (h (i + 1))) :
    ∀ i j, i < j → j ≤ k → (h i).v.spin ≠ (h j).v.spin := by
  have hinv : ∀ m ≤ k, ∃ w : IntVel,
      (h m).v = decoded m w ∧
      ¬ (7 : ℤ) ∣ contact (h m).wall w ∧
      (0 < m → ¬ (7 : ℤ) ∣ w.spin) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨u, hv0, hc0, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨w, hwv, hwc, -⟩
      rcases hstep m (by omega) with ⟨t, -, -, hne, hv, -⟩
      refine ⟨intImpact (h m).wall w, ?_, ?_, ?_⟩
      · rw [hv, hwv, impact_decoded]
      · exact not_dvd_contact_intImpact (h m).wall (h (m + 1)).wall hne w hwc
      · intro _
        exact not_dvd_spin_intImpact (h m).wall w hwc
  intro i j hij hjk heq
  rcases hinv i (by omega) with ⟨wi, hwi, -, -⟩
  rcases hinv j hjk with ⟨wj, hwj, -, hnd⟩
  have hndj : ¬ (7 : ℤ) ∣ wj.spin := hnd (by omega)
  rw [hwi, hwj] at heq
  dsimp only [decoded] at heq
  have h7i : (7 : ℝ) ^ i ≠ 0 := by positivity
  have h7j : (7 : ℝ) ^ j ≠ 0 := by positivity
  have hpow : (7 : ℝ) ^ j = (7 : ℝ) ^ i * (7 : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij)]
  have hreal : (wi.spin : ℝ) * (7 : ℝ) ^ (j - i) = (wj.spin : ℝ) := by
    have hmul := congrArg (fun x => x * (7 : ℝ) ^ j) heq
    rw [div_mul_cancel₀ _ h7j] at hmul
    rw [hpow, div_mul_eq_mul_div, mul_comm ((wi.spin : ℝ)) _, mul_assoc,
      mul_div_cancel_left₀ _ h7i, mul_comm] at hmul
    exact hmul
  have hint : wi.spin * (7 : ℤ) ^ (j - i) = wj.spin := by
    exact_mod_cast hreal
  have hdvd : (7 : ℤ) ∣ wj.spin := by
    set d := j - i - 1
    have hsub : j - i = d + 1 := by omega
    refine ⟨wi.spin * (7 : ℤ) ^ d, ?_⟩
    rw [← hint, hsub, pow_succ]
    ring
  exact hndj hdvd

theorem solution : type_of% @OMA.S_mo_151174.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s u v; exact law_iff_impact ha s u v
    · intro s u; exact ⟨energy_impact ha s u, impact_involutive ha s u⟩
    · intro P Q t hfl; exact flight_inside hfl
    · intro P Q R t u h1 h2; exact flight_unique h1 h2
    · intro P Q; exact two_cycle_iff ha P Q
    · intro P Q h; exact two_cycle_geometry ha h
    · intro z hz0 hz1; exact families_prop ha hz0 hz1
    · intro i; exact diamond_prop ha i
  · exact example_flights
  · exact example_orbit
  · exact spin_nonrepeating
  · intro k h h0 hstep
    apply spin_nonrepeating k h ⟨1, -1, 0⟩
    · rw [h0]; simp [exampleHit, decoded]
    · rw [h0]; simp [exampleHit, contact]
    · exact hstep

end OMA.S_mo_151174_Proof

theorem OMA.solution : type_of% @OMA.S_mo_151174.main :=
  OMA.S_mo_151174_Proof.solution
