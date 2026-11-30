import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @Mapika

/-! Split the normalized additive-twist continuation for rational elliptic curves.
Character orthogonality on every gcd stratum includes all nonunits, for arbitrary
denominators. Induction using a quadratic Euler factor eliminates dilated coefficients,
and the Dirichlet monomial for padding is uniformly bounded on the registered strip.
This formalizes a classical additive-to-multiplicative method. See Birch–Stevens,
Nordentoft on nonprimitive characters, and Sutherland on elliptic Euler factors.
Karataam normalized the target and carterleffen supplied the converse reduction. -/
open Finset

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- Euler coefficient recurrence at every prime, including the bad local factors. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ p : ℕ, p.Prime →
    ∃ A C : ℂ, ∀ m : ℕ, (E.LFunction (p*m) : ℂ) =
      A*(E.LFunction m : ℂ)-C*(if p∣m then (E.LFunction (m/p) : ℂ) else 0)

/-- Ordinary absolute convergence, and the completed continuations of the
multiplicative twists. The coefficient recurrence supplies the missing nonunit strata. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ s : ℂ, 3/2 < s.re → LSeriesSummable (fun n => (E.LFunction n : ℂ)) s) ∧
    ∀ q : ℕ, 0<q → ∀ χ : DirichletCharacter ℂ q,
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3/2 < s.re → L s = ((2 * Real.pi : ℝ) : ℂ)^(-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => χ (n : ZMod q) * (E.LFunction n : ℂ)) s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical



  have residue_expansion {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (c : ℂ)
      (outside : ∀ x : ZMod q, ¬ IsUnit x → w x = c) :
      ∃ A : DirichletCharacter ℂ q → ℂ, ∀ x : ZMod q, w x = c + ∑ χ, A χ * χ x := by
    classical
    let coeff (χ : DirichletCharacter ℂ q) :=
      ∑ u : (ZMod q)ˣ, ((w (u : ZMod q) - c) / (q.totient : ℂ)) * χ ((u : ZMod q)⁻¹)
    refine ⟨coeff, fun x => ?_⟩
    have nn : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    have rearrange : (∑ χ : DirichletCharacter ℂ q, coeff χ * χ x) =
        ∑ u : (ZMod q)ˣ, ((w (u : ZMod q) - c) / (q.totient : ℂ)) *
            (if (u : ZMod q) = x then (q.totient : ℂ) else 0) := by
      simp only [coeff,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [←Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit x]
    rw [rearrange]
    by_cases hx : IsUnit x
    · obtain ⟨v,rfl⟩ := hx
      simp only [Units.val_inj,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      field_simp
      ring
    · have ne (u : (ZMod q)ˣ) : (u : ZMod q) ≠ x := fun e => hx (e ▸ u.isUnit)
      simp [ne,outside x hx]


  let twist {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) : ℕ → ℂ :=
    fun n => χ (n : ZMod q) * f n


  let gammaFactor (s : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s

  let Continues (f : ℕ → ℂ) : Prop :=
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3/2 < s.re → L s = gammaFactor s * LSeries f s

  have completed_combination {ι : Type} [Fintype ι]
      (A : ι → ℂ) (f : ι → ℕ → ℂ)
      (summable : ∀ i (s : ℂ), 3/2 < s.re → LSeriesSummable (f i) s)
      (known : ∀ i, Continues (f i)) : Continues (∑ i, A i • f i) := by
    classical
    choose L hL major hEq using known
    choose M hM using major
    refine ⟨fun s => ∑ i, A i * L i s, ?_, ⟨∑ i, ‖A i‖ * M i, ?_⟩, ?_⟩
    · exact Differentiable.fun_sum (fun i _ => (hL i).const_mul _)
    · intro s hs
      exact (norm_sum_le ..).trans (sum_le_sum (fun i _ =>
        by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM i s hs) (norm_nonneg _)))
    · intro s hs
      rw [LSeries_sum (fun i _ => (summable i s hs).smul (A i)),Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [hEq i s hs, LSeries_smul]
      ring





  let pad (d : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
    if d ∣ n then g (n / d) else 0

  have pad_zero (d : ℕ) (g : ℕ → ℂ) : pad d g 0 = g 0 := by simp [pad]
  have pad_one (g : ℕ → ℂ) : pad 1 g = g := by funext n; simp [pad]
  have pad_multiple {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (n : ℕ) :
      pad d g (d*n) = g n := by simp [pad,Nat.mul_div_cancel_left n hd]

  have term_pad_multiple {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (s : ℂ) (n : ℕ) :
      LSeries.term (pad d g) s (d*n) = (d : ℂ)^(-s) * LSeries.term g s n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hd.ne' hn),LSeries.term_of_ne_zero hn,
      pad_multiple hd,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,Complex.cpow_neg]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

  have term_pad_outside (d : ℕ) (g : ℕ → ℂ) (s : ℂ) (n : ℕ)
      (hn : n ∉ Set.range (fun m : ℕ => d*m)) : LSeries.term (pad d g) s n = 0 := by
    have h : ¬ d ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [LSeries.term,pad,h]


  have summable_pad_iff {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (s : ℂ) :
      LSeriesSummable (pad d g) s ↔ LSeriesSummable g s := by
    have inj : Function.Injective (fun m : ℕ => d*m) := fun _ _ => Nat.mul_left_cancel hd
    change Summable (LSeries.term (pad d g) s) ↔ Summable (LSeries.term g s)
    rw [←inj.summable_iff (term_pad_outside d g s)]
    simp only [Function.comp_def, term_pad_multiple hd]
    exact summable_mul_left_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hd.ne')))


  have lseries_pad {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (s : ℂ) :
      LSeries (pad d g) s = (d : ℂ)^(-s) * LSeries g s := by
    have inj : Function.Injective (fun m : ℕ => d*m) := fun _ _ => Nat.mul_left_cancel hd
    unfold LSeries
    rw [←inj.tsum_eq (f := LSeries.term (pad d g) s) (fun n h => by
      by_contra hn
      exact h (term_pad_outside d g s n hn))]
    simp only [term_pad_multiple hd,tsum_mul_left]

  have norm_dilation_le_one {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 0 ≤ s.re) :
      ‖(d : ℂ)^(-s)‖ ≤ 1 := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hd)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by simpa using hs)


  have continues_pad {d : ℕ} (hd : 0 < d) {g : ℕ → ℂ} (h : Continues g) :
      Continues (pad d g) := by
    obtain ⟨L,hol,⟨M,bound⟩,matchL⟩ := h
    refine ⟨fun s => (d : ℂ)^(-s) * L s, ?_, ⟨M,?_⟩, ?_⟩
    · exact (differentiable_id.neg.const_cpow (.inl (by exact_mod_cast hd.ne'))).mul hol
    · intro s hs
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_dilation_le_one hd hs.1)).trans (bound s hs)
    · intro s hs
      change (d : ℂ)^(-s) * L s = _
      rw [matchL s hs,lseries_pad hd]
      ring




  let Divisor (q : ℕ) := { d // d ∈ q.divisors }

  have divisor_dvd {q : ℕ} (d : Divisor q) : d.val ∣ q :=
    (Nat.mem_divisors.mp d.property).1

  have divisor_pos {q : ℕ} (d : Divisor q) : 0 < d.val :=
    Nat.pos_of_dvd_of_pos (divisor_dvd d) (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2)

  let divisorModNe {q : ℕ} (d : Divisor q) : NeZero (q / d.val) := by
    exact ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2)
      (divisor_dvd d)) (divisor_pos d)).ne'⟩

  let sectionWeight {q : ℕ} (w : ZMod q → ℂ) (d : Divisor q) (x : ZMod (q/d.val)) : ℂ :=
    if IsUnit x then w ((d.val*x.val : ℕ) : ZMod q) else 0

  have section_eval {q n : ℕ} [NeZero q] (w : ZMod q → ℂ) (d : Divisor q)
      (hd : d.val ∣ n) : sectionWeight w d ((n/d.val : ℕ) : ZMod (q/d.val)) =
      if d.val = n.gcd q then w (n : ZMod q) else 0 := by
    have hneq : 0 < n.gcd q := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne q))
    have eq : (n/d.val).Coprime (q/d.val) ↔ d.val=n.gcd q := by
      constructor
      · intro hc
        have h : n.gcd q / d.val = 1 := (Nat.gcd_div hd (divisor_dvd d)).symm.trans hc
        have hmd := Nat.div_mul_cancel (Nat.dvd_gcd hd (divisor_dvd d))
        rwa [h,one_mul] at hmd
      · intro h
        rw [h]
        exact Nat.coprime_div_gcd_div_gcd hneq
    simp only [sectionWeight,ZMod.isUnit_iff_coprime,eq]
    split
    · congr 1
      rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
      have he := Nat.ModEq.mul_left' d.val (Nat.mod_modEq (n/d.val) (q/d.val))
      rwa [Nat.mul_div_cancel' (divisor_dvd d), Nat.mul_div_cancel' hd] at he
    · rfl

  let GCDCharacter (q : ℕ) := (d : Divisor q) × DirichletCharacter ℂ (q/d.val)

  let stratumCharacter {q : ℕ} (i : GCDCharacter q) (n : ℕ) : ℂ :=
    if i.1.val ∣ n then i.2 ((n/i.1.val : ℕ) : ZMod (q/i.1.val)) else 0


  have all_residue_expansion {q : ℕ} [NeZero q] (w : ZMod q → ℂ) :
      ∃ A : GCDCharacter q → ℂ, ∀ n : ℕ, w (n : ZMod q) = ∑ i, A i * stratumCharacter i n := by
    classical
    have profiles (d : Divisor q) := residue_expansion (sectionWeight w d) 0
      (fun x hx => by simp [sectionWeight,hx])
    choose B hB using profiles
    refine ⟨fun i => B i.1 i.2,fun n => ?_⟩
    symm
    rw [Fintype.sum_sigma]
    let g : Divisor q := ⟨n.gcd q,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,NeZero.ne q⟩⟩
    have slice (d : Divisor q) : (∑ χ : DirichletCharacter ℂ (q/d.val),
        B d χ * stratumCharacter ⟨d,χ⟩ n) = if d=g then w (n : ZMod q) else 0 := by
      by_cases hd : d.val ∣ n
      · simp only [stratumCharacter,if_pos hd]
        have he := hB d ((n/d.val : ℕ) : ZMod (q/d.val))
        rw [zero_add, section_eval w d hd] at he
        have eqg : d=g ↔ d.val = n.gcd q := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
        simpa only [eqg] using he.symm
      · have ne : d ≠ g := by
          intro eq
          apply hd
          rw [eq]
          exact Nat.gcd_dvd_left ..
        simp [stratumCharacter,ne,hd]
    change (∑ d, ∑ χ, B d χ * stratumCharacter ⟨d,χ⟩ n) = _
    simp_rw [slice]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ h; simp [h]
    · simp



  let AnalyticData (f : ℕ → ℂ) : Prop :=
    (∀ s : ℂ, 3/2 < s.re → LSeriesSummable f s) ∧ Continues f

  have data_pad {f : ℕ → ℂ} (h : AnalyticData f) {d : ℕ} (hd : 0<d) :
      AnalyticData (pad d f) := ⟨fun s hs => (summable_pad_iff hd f s).mpr (h.1 s hs),continues_pad hd h.2⟩

  have data_linear {f g : ℕ → ℂ} (hf : AnalyticData f) (hg : AnalyticData g)
      (a b : ℂ) : AnalyticData (fun n => a*f n-b*g n) := by
    let F : Bool → ℕ → ℂ := fun z => if z then f else g
    let A : Bool → ℂ := fun z => if z then a else -b
    have eq : (fun n => a*f n-b*g n) = ∑ i, A i • F i := by
      funext n
      simp [A,F,sub_eq_add_neg]
    have h (z : Bool) : AnalyticData (F z) := by cases z <;> simp [F,hf,hg]
    rw [eq]
    exact ⟨fun s hs => LSeriesSummable.sum (fun i _ => ((h i).1 s hs).smul (A i)),
      completed_combination A F (fun i => (h i).1) (fun i => (h i).2)⟩


  let PrimeRecurrence (f : ℕ → ℂ) : Prop :=
    ∀ p : ℕ, p.Prime → ∃ A C : ℂ, ∀ m : ℕ,
      f (p*m) = A*f m-C*(if p∣m then f (m/p) else 0)

  let sampledTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (d : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
    fun n => χ (n : ZMod q)*f (d*n)

  have all_sampled_twists {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ)
      (rec : PrimeRecurrence f) (base : AnalyticData (twist χ f)) (d : ℕ) (hd : 0<d) :
      AnalyticData (sampledTwist χ d f) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hone : d=1
      · subst d
        have hfg : sampledTwist χ 1 f = twist χ f := by funext n; simp only [sampledTwist,twist,one_mul]
        rw [hfg]
        exact base
      let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hone
      let e := d/p
      have he : p*e=d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
      have hepos : 0<e := Nat.div_pos (Nat.le_of_dvd hd (Nat.minFac_dvd d)) hp.pos
      have helt : e<d := Nat.div_lt_self hd hp.one_lt
      obtain ⟨A,C,hrec⟩ := rec p hp
      by_cases hpe : p∣e
      · have heq : p*(e/p)=e := Nat.mul_div_cancel' hpe
        have heppos : 0<e/p := Nat.div_pos (Nat.le_of_dvd hepos hpe) hp.pos
        have hep_lt : e/p < d := (Nat.div_le_self ..).trans_lt helt
        convert data_linear (ih e helt hepos) (ih (e/p) hep_lt heppos) A C using 1
        funext n
        change χ (n : ZMod q)*f (d*n) = _
        rw [←he,Nat.mul_assoc,hrec,if_pos (dvd_mul_of_dvd_left hpe n)]
        have div_eq : e*n/p=(e/p)*n := by
          conv_lhs => rw [←heq,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
        rw [div_eq]
        simp only [sampledTwist]; ring
      · have eq : sampledTwist χ d f =
            fun n => A*(sampledTwist χ e f n)-(C*χ (p : ZMod q))*(pad p (sampledTwist χ e f) n) := by
          funext n
          change χ (n : ZMod q)*f (d*n) = _
          rw [←he,Nat.mul_assoc,hrec]
          by_cases hn : p∣n
          · obtain ⟨u,rfl⟩ := hn
            have hdiv : e*(p*u)/p=e*u := by
              rw [show e*(p*u)=p*(e*u) by ac_rfl,Nat.mul_div_cancel_left _ hp.pos]
            simp only [dvd_mul_of_dvd_right (dvd_mul_right p u) e,if_true,hdiv,
              pad_multiple hp.pos,Nat.cast_mul,map_mul,sampledTwist]
            ring
          · have hno : ¬p∣e*n := fun h => (hp.dvd_mul.mp h).elim hpe hn
            simp [hno,hn,pad,sampledTwist]
            ring
        rw [eq]
        exact data_linear (ih e helt hepos) (data_pad (ih e helt hepos) hp.pos) _ _




  have all_periodic_twists {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (f : ℕ → ℂ)
      (rec : PrimeRecurrence f)
      (base : ∀ m : ℕ, 0 < m → ∀ χ : DirichletCharacter ℂ m, AnalyticData (twist χ f)) :
      Continues (fun n => f n*w (n : ZMod q)) := by
    classical
    obtain ⟨A,hA⟩ := all_residue_expansion w
    let F (i : GCDCharacter q) := pad i.1.val (sampledTwist i.2 i.1.val f)
    have ready (i : GCDCharacter q) : AnalyticData (F i) := by
      have hs := all_sampled_twists i.2 f rec (base _ (Nat.pos_of_ne_zero (NeZero.ne _)) i.2)
        i.1.val (divisor_pos _)
      exact ⟨fun s h => (summable_pad_iff (divisor_pos _) _ s).mpr (hs.1 s h),continues_pad (divisor_pos _) hs.2⟩
    have coeff (i : GCDCharacter q) (n : ℕ) : F i n = f n * stratumCharacter i n := by
      by_cases hd : i.1.val ∣ n
      · simp [F,pad,sampledTwist,stratumCharacter,hd,Nat.mul_div_cancel' hd,mul_comm]
      · simp [F,pad,stratumCharacter,hd]
    have eq : (fun n => f n*w (n : ZMod q))= ∑ i, A i • F i := by
      funext n
      rw [hA n,Finset.mul_sum,Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul,coeff]; ring
    rw [eq]
    exact completed_combination A F (fun i => (ready i).1) (fun i => (ready i).2)

  have all_rational_twists (r : ℚ) (f : ℕ → ℂ) (rec : PrimeRecurrence f)
      (base : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, AnalyticData (twist χ f)) :
      Continues (fun n : ℕ => f n * Complex.exp (2*Real.pi*Complex.I*n*((r:ℝ):ℂ))) := by
    let : NeZero r.den := ⟨r.den_nz⟩
    let w (x : ZMod r.den) : ℂ := ZMod.stdAddChar ((r.num : ZMod r.den)*x)
    have he (n : ℕ) : w (n : ZMod r.den) = Complex.exp (2*Real.pi*Complex.I*n*((r:ℝ):ℂ)) := by
      change ZMod.stdAddChar _ = _
      rw [show (r.num : ZMod r.den)*(n : ZMod r.den) = ((r.num*(n:ℤ):ℤ) : ZMod r.den) by push_cast; rfl,
        ZMod.stdAddChar_coe,Complex.ofReal_ratCast,Rat.cast_def]
      push_cast
      congr 1
      ring
    simpa only [he] using all_periodic_twists w f rec base

  intro arithmetic analytic E hE r _ _
  obtain ⟨absConv,multiplicative⟩ := analytic E
  apply all_rational_twists r (fun n => (E.LFunction n : ℂ)) (arithmetic E)
  intro q hq χ
  exact ⟨fun s hs => χ.LSeriesSummable_mul (absConv s hs),multiplicative q hq χ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1
