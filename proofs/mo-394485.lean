import OMAStatements.S_mo_394485

open OMA.S_mo_394485

private theorem intSquareBound {a R : ℤ} (hlo : -R ≤ a) (hhi : a ≤ R) :
    a ^ 2 ≤ R ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ R + a by omega)]

private theorem coordinateBound {a b R : ℤ} (hR : 0 ≤ R)
    (h : a ^ 2 + b ^ 2 ≤ R ^ 2) : -R ≤ a ∧ a ≤ R := by
  constructor
  · by_contra! hn
    have h₁ : 0 < -a - R := by omega
    have h₂ : 0 < -a + R := by omega
    nlinarith [mul_pos h₁ h₂, sq_nonneg b]
  · by_contra! hn
    have h₁ : 0 < a - R := by omega
    have h₂ : 0 < a + R := by omega
    nlinarith [mul_pos h₁ h₂, sq_nonneg b]

private theorem verticalRoom {a R : ℤ} (hR : 1 ≤ R)
    (hlo : -R < a) (hhi : a < R) : a ^ 2 + 1 ≤ R ^ 2 := by
  have hs : a ^ 2 ≤ (R - 1) ^ 2 :=
    intSquareBound (show -(R - 1) ≤ a by omega) (show a ≤ R - 1 by omega)
  nlinarith

private theorem gridIdentity {R : ℤ} {f : Velocity → ℝ}
    (H : ∀ q : Collision, q.allowed R → q.change f = 0) {a b : ℤ}
    (hp : inBall R (a,b)) :
    f (a,b) = f (a,0) + f (0,b) - f (0,0) := by
  have h : a ^ 2 + b ^ 2 ≤ R ^ 2 := hp
  have hc := H ⟨(a,b), (0,0), (a,0), (0,b)⟩ (by
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [inBall, energy] using sq_nonneg R
    · simp only [inBall, energy, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      nlinarith [sq_nonneg b]
    · simp only [inBall, energy, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      nlinarith [sq_nonneg a]
    · change (a + 0, b + 0) = (a + 0, 0 + b)
      simp
    · dsimp [energy]
      ring)
  change f (a,b) + f (0,0) - (f (a,0) + f (0,b)) = 0 at hc
  linarith

private theorem curveX {R : ℤ} {f : Velocity → ℝ} (hR : 1 ≤ R)
    (H : ∀ q : Collision, q.allowed R → q.change f = 0)
    (a : ℤ) (hlo : -R < a) (hhi : a < R) :
    f (a-1,0) + f (a+1,0) - 2 * f (a,0) =
      f (0,-1) + f (0,1) - 2 * f (0,0) := by
  have hm : inBall R (a,-1) := by simpa [inBall, energy] using verticalRoom hR hlo hhi
  have hp : inBall R (a,1) := by simpa [inBall, energy] using verticalRoom hR hlo hhi
  have hc := H ⟨(a-1,0), (a+1,0), (a,-1), (a,1)⟩ (by
    refine ⟨?_, ?_, hm, hp, ?_, ?_⟩
    · simpa [inBall, energy] using
        (intSquareBound (a := a-1) (R := R) (by omega) (by omega))
    · simpa [inBall, energy] using
        (intSquareBound (a := a+1) (R := R) (by omega) (by omega))
    · change (a - 1 + (a + 1), (0 : ℤ) + 0) = (a + a, (-1 : ℤ) + 1)
      congr 1
      all_goals ring
    · dsimp [energy]
      ring)
  change f (a-1,0) + f (a+1,0) - (f (a,-1) + f (a,1)) = 0 at hc
  rw [gridIdentity H hm, gridIdentity H hp] at hc
  linarith

private theorem curveY {R : ℤ} {f : Velocity → ℝ} (hR : 1 ≤ R)
    (H : ∀ q : Collision, q.allowed R → q.change f = 0)
    (b : ℤ) (hlo : -R < b) (hhi : b < R) :
    f (0,b-1) + f (0,b+1) - 2 * f (0,b) =
      f (-1,0) + f (1,0) - 2 * f (0,0) := by
  have hs := verticalRoom hR hlo hhi
  have hm : inBall R (-1,b) := by
    simp only [inBall, energy] at *
    nlinarith
  have hp : inBall R (1,b) := by
    simp only [inBall, energy] at *
    nlinarith
  have hc := H ⟨(0,b-1), (0,b+1), (-1,b), (1,b)⟩ (by
    refine ⟨?_, ?_, hm, hp, ?_, ?_⟩
    · simpa [inBall, energy] using
        (intSquareBound (a := b-1) (R := R) (by omega) (by omega))
    · simpa [inBall, energy] using
        (intSquareBound (a := b+1) (R := R) (by omega) (by omega))
    · change ((0 : ℤ) + 0, b - 1 + (b + 1)) = ((-1 : ℤ) + 1, b + b)
      congr 1
      all_goals ring
    · dsimp [energy]
      ring)
  change f (0,b-1) + f (0,b+1) - (f (-1,b) + f (1,b)) = 0 at hc
  rw [gridIdentity H hm, gridIdentity H hp] at hc
  linarith

private theorem reconstruct {R : ℤ} {g : ℤ → ℝ} {η : ℝ} (hR : 1 ≤ R)
    (H : ∀ a, -R < a → a < R → g (a-1) + g (a+1) - 2 * g a = η) :
    ∀ a, -R ≤ a → a ≤ R →
      g a = g 0 + (g 1 - g 0 - η / 2) * (a : ℝ) + η / 2 * (a : ℝ)^2 := by
  let P := fun a : ℤ => g 0 + (g 1 - g 0 - η / 2) * (a : ℝ) + η / 2 * (a : ℝ)^2
  have hp (a : ℤ) : P (a-1) + P (a+1) - 2 * P a = η := by
    dsimp [P]
    push_cast
    ring
  have h0 : g 0 = P 0 := by simp [P]
  have h1 : g 1 = P 1 := by norm_num [P]; ring
  have hneg : g (-1) = P (-1) := by
    have h := H 0 (by omega) (by omega)
    have h' := hp 0
    norm_num at h h'
    linarith
  have pos (n : ℕ) : (n : ℤ) ≤ R → g n = P n ∧
      (g ((n : ℤ)-1) = P ((n : ℤ)-1)) := by
    induction n with
    | zero =>
      intro _
      simpa using And.intro h0 hneg
    | succ n ih =>
      intro hn
      obtain ⟨hn₀, hn₁⟩ := ih (by omega)
      have hc := H (n : ℤ) (by omega) (by omega)
      have hc' := hp (n : ℤ)
      push_cast
      refine ⟨?_, ?_⟩
      · linarith
      · convert hn₀ using 2 <;> omega
  have neg (n : ℕ) : -(n : ℤ) ≥ -R → g (-(n : ℤ)) = P (-(n : ℤ)) ∧
      (g (-(n : ℤ)+1) = P (-(n : ℤ)+1)) := by
    induction n with
    | zero =>
      intro _
      simpa using And.intro h0 h1
    | succ n ih =>
      intro hn
      obtain ⟨hn₀, hn₁⟩ := ih (by omega)
      have hc := H (-(n : ℤ)) (by omega) (by omega)
      have hc' := hp (-(n : ℤ))
      have heq : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      rw [heq]
      refine ⟨by linarith, ?_⟩
      convert hn₀ using 2 <;> omega
  intro a ha hb
  change g a = P a
  cases a with
  | ofNat n => exact (pos n hb).1
  | negSucc n =>
    have heq : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [heq] at ha ⊢
    exact (neg (n+1) ha).1

private theorem collisionInvariant {R : ℤ} (hR : 1 ≤ R) {f : Velocity → ℝ}
    (H : ∀ q : Collision, q.allowed R → q.change f = 0) :
    ∃ α β γ δ : ℝ, ∀ p, inBall R p →
      f p = α + β * (p.1 : ℝ) + γ * (p.2 : ℝ) + δ * (energy p : ℝ) := by
  let η := f (0,-1) + f (0,1) - 2 * f (0,0)
  have hη : f (-1,0) + f (1,0) - 2 * f (0,0) = η := by
    simpa [η] using curveX hR H 0 (by omega) (by omega)
  have hx := reconstruct (g := fun a => f (a,0)) (η := η) hR (curveX hR H)
  have hy := reconstruct (g := fun b => f (0,b)) (η := η) hR (by
    intro b hb₁ hb₂
    exact (curveY hR H b hb₁ hb₂).trans hη)
  refine ⟨f (0,0), f (1,0) - f (0,0) - η/2, f (0,1) - f (0,0) - η/2, η/2, ?_⟩
  rintro ⟨a,b⟩ hp
  have hab : a^2 + b^2 ≤ R^2 := hp
  have ha := coordinateBound (by omega : 0 ≤ R) hab
  have hb := coordinateBound (a := b) (b := a) (by omega : 0 ≤ R) (by linarith)
  rw [gridIdentity H hp, hx a ha.1 ha.2, hy b hb.1 hb.2]
  dsimp [energy]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_394485.main := by
  classical
  intro R hR events hevents rate hrate x hpos
  constructor
  · intro heq
    let f := fun p => Real.log (x p)
    have hterm (q : Collision) (hq : q ∈ events) :
        rate q * q.flux x * q.change f ≤ 0 := by
      obtain ⟨ha,hb,hc,hd,_,_⟩ := (hevents q).mp hq
      have hab := mul_pos (hpos _ ha) (hpos _ hb)
      have hcd := mul_pos (hpos _ hc) (hpos _ hd)
      change rate q * (x q.c * x q.d - x q.a * x q.b) *
          (Real.log (x q.a) + Real.log (x q.b) -
            (Real.log (x q.c) + Real.log (x q.d))) ≤ 0
      rw [← Real.log_mul (hpos _ ha).ne' (hpos _ hb).ne',
        ← Real.log_mul (hpos _ hc).ne' (hpos _ hd).ne']
      rcases le_total (x q.a * x q.b) (x q.c * x q.d) with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hrate q hq).le (sub_nonneg.mpr h))
          (sub_nonpos.mpr (Real.strictMonoOn_log.monotoneOn hab hcd h))
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hrate q hq).le (sub_nonpos.mpr h))
          (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hcd hab h))
    have hzero (q : Collision) (hq : q ∈ events) :
        rate q * q.flux x * q.change f = 0 := by
      by_contra! hn
      have hlt : rate q * q.flux x * q.change f < 0 :=
        lt_of_le_of_ne (hterm q hq) hn
      have hle : (∑ z ∈ events.erase q, rate z * z.flux x * z.change f) ≤ 0 :=
        Finset.sum_nonpos fun z hz => hterm z (Finset.mem_of_mem_erase hz)
      have hh := heq f
      rw [← Finset.sum_erase_add _ _ hq] at hh
      linarith
    have hInv (q : Collision) (hq : q.allowed R) : q.change f = 0 := by
      have hm := (hevents q).mpr hq
      rcases mul_eq_zero.mp (hzero q hm) with hr | h
      · have hz := (mul_eq_zero.mp hr).resolve_left (hrate q hm).ne'
        obtain ⟨ha,hb,hc,hd,_,_⟩ := hq
        change x q.c * x q.d - x q.a * x q.b = 0 at hz
        change Real.log (x q.a) + Real.log (x q.b) -
            (Real.log (x q.c) + Real.log (x q.d)) = 0
        rw [← Real.log_mul (hpos _ ha).ne' (hpos _ hb).ne',
          ← Real.log_mul (hpos _ hc).ne' (hpos _ hd).ne',
          sub_eq_zero.mp hz, sub_self]
      · exact h
    obtain ⟨α, β, γ, δ, hf⟩ := collisionInvariant hR hInv
    refine ⟨α, β, γ, δ, fun p hp => ?_⟩
    rw [← hf p hp]
    exact (Real.exp_log (hpos p hp)).symm
  · rintro ⟨α, β, γ, δ, hx⟩ φ
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨ha,hb,hc,hd,hm,he⟩ := (hevents q).mp hq
    have h₁ := congrArg Prod.fst hm
    have h₂ := congrArg Prod.snd hm
    change q.a.1 + q.b.1 = q.c.1 + q.d.1 at h₁
    change q.a.2 + q.b.2 = q.c.2 + q.d.2 at h₂
    have h₁' : (q.a.1 : ℝ) + (q.b.1 : ℝ) = (q.c.1 : ℝ) + (q.d.1 : ℝ) := by
      exact_mod_cast h₁
    have h₂' : (q.a.2 : ℝ) + (q.b.2 : ℝ) = (q.c.2 : ℝ) + (q.d.2 : ℝ) := by
      exact_mod_cast h₂
    have he' : (energy q.a : ℝ) + (energy q.b : ℝ) =
        (energy q.c : ℝ) + (energy q.d : ℝ) := by exact_mod_cast he
    have hz : q.flux x = 0 := by
      unfold Collision.flux
      rw [hx _ hc, hx _ hd, hx _ ha, hx _ hb, ← Real.exp_add, ← Real.exp_add]
      apply sub_eq_zero.mpr
      congr 1
      nlinarith [congrArg (β * ·) h₁', congrArg (γ * ·) h₂', congrArg (δ * ·) he']
    rw [hz, mul_zero, zero_mul]
