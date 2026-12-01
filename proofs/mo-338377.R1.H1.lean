import OMAReductions.R_mo_338377_R1

/-!
The convergence question was posed by user142929 on MathOverflow (question 338377).
Reduction #111424 isolates the unsigned limit. The limit follows
from a trapping interval in which zero is the unique fixed point of the second iterate.
-/

open Filter Topology

namespace MO338377PrimeRatio

private lemma primeCounting_nth (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  have h := Nat.primeCounting'_nth_eq n
  simpa [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.prime_nth_prime] using h

private lemma nth_prime_succ_lower (n : ℕ) :
    2 * n + 3 ≤ Nat.nth Nat.Prime (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change 2 * (n + 1) + 3 ≤ Nat.nth Nat.Prime (n + 2)
    have mono : Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime (n + 2) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self (n + 1))
    have h₁ := Nat.add_two_le_nth_prime (n + 1)
    have h₂ := Nat.add_two_le_nth_prime (n + 2)
    obtain ⟨u, hu⟩ := (Nat.prime_nth_prime (n+1)).odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := (Nat.prime_nth_prime (n+2)).odd_of_ne_two (by omega)
    omega

theorem bounds (n : ℕ) :
    0 ≤ ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n ∧
    ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n ≤ 2 / 3 := by
  refine ⟨by positivity, ?_⟩
  have hp : (0 : ℝ) < Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).pos
  apply (div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 3)).2
  exact_mod_cast (show (n + 1) * 3 ≤ 2 * Nat.nth Nat.Prime n by
    cases n with
    | zero => simp
    | succ k => have := nth_prime_succ_lower k; omega)

theorem tendsto_zero :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun n => Nat.nth Nat.Prime n
  have ht : Tendsto p atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h₁ : Tendsto (fun n => (Real.log 4 + 1) / Real.log (p n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
  · exact Filter.Eventually.of_forall (fun n => (bounds n).1)
  · filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))] with n hn
    have hp : 0 < p n := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime n).pos
    have hlog : 0 < Real.log (p n) := Real.log_pos (by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime n).one_lt)
    change ((n + 1 : ℕ) : ℝ) / p n ≤ _
    rw [div_le_div_iff₀ hp hlog]
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ (Real.log 4 + 1) * p n / Real.log (p n) := by
      simpa [p, primeCounting_nth] using hn
    exact (le_div_iff₀ hlog).mp hn'

end MO338377PrimeRatio

namespace MO338377

private theorem quadratic_stability (x e : ℕ → ℝ) (hx : x 0 = 1)
    (step : ∀ n, x (n + 1) = x n ^ 2 - x n + e n)
    (bounds : ∀ n, 0 ≤ e n ∧ e n ≤ 2 / 3)
    (vanish : Tendsto e atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have quad (z : ℝ) (lo : -(1/4) ≤ z) (hi : z ≤ 1) :
      -(1/4) ≤ z^2-z ∧ z^2-z ≤ 5/16 := by
    constructor
    · nlinarith [sq_nonneg (z-1/2)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ z+1/4) (by linarith : 0 ≤ 1-z)]
  have trap (n : ℕ) : -(1/4) ≤ x n ∧ x n ≤ 1 := by
    induction n with
    | zero => rw [hx]; norm_num
    | succ n ih =>
      obtain ⟨hs, ht⟩ := quad _ ih.1 ih.2
      obtain ⟨he, hf⟩ := bounds n
      rw [step]
      constructor <;> linarith
  have tail : ∀ᶠ n in atTop, x n ≤ 1/2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (vanish.eventually_lt_const (by norm_num : (0:ℝ)<1/8))
    apply eventually_atTop.2
    refine ⟨N+1, ?_⟩
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := (quad _ (trap j).1 (trap j).2).2
    have h' := hN j (by omega)
    rw [step]
    linarith
  let g := fun z : ℝ => min z (1/2) ^ 2 - min z (1/2)
  have hg : Antitone g := by
    intro a b hab
    have h := min_le_min_right (1/2 : ℝ) hab
    have h1 := min_le_right a (1/2 : ℝ)
    have h2 := min_le_right b (1/2 : ℝ)
    change (min b (1/2))^2 - _ ≤ (min a (1/2))^2 - _
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1-min a (1/2)-min b (1/2) by linarith)]
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hxup : atTop.IsBoundedUnder (· ≤ ·) x :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (trap n).2)
  have hxlo : atTop.IsBoundedUnder (· ≥ ·) x :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (trap n).1)
  have hgup : atTop.IsBoundedUnder (· ≤ ·) (g ∘ x) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => hg (trap n).1)
  have hglo : atTop.IsBoundedUnder (· ≥ ·) (g ∘ x) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => hg (trap n).2)
  have eqtail : (fun n => x (n+1)) =ᶠ[atTop] ((g ∘ x) + e) := by
    filter_upwards [tail] with n hn
    simp only [Pi.add_apply, Function.comp_apply, g, min_eq_left hn, step]
  have sup_add : limsup ((g ∘ x) + e) atTop = limsup (g ∘ x) atTop := by
    apply le_antisymm
    · simpa only [vanish.limsup_eq, add_zero] using
        (limsup_add_le hglo hgup vanish.isCoboundedUnder_le vanish.isBoundedUnder_le)
    · simpa only [vanish.liminf_eq, add_zero] using
        (le_limsup_add hgup hglo.isCobounded_flip vanish.isBoundedUnder_le vanish.isBoundedUnder_ge)
  have inf_add : liminf ((g ∘ x) + e) atTop = liminf (g ∘ x) atTop := by
    apply le_antisymm
    · simpa only [vanish.limsup_eq, zero_add, add_comm e (g ∘ x)] using
        (liminf_add_le vanish.isBoundedUnder_ge vanish.isBoundedUnder_le hglo hgup.isCobounded_flip)
    · simpa only [vanish.liminf_eq, add_zero] using
        (le_liminf_add hglo hgup vanish.isBoundedUnder_ge vanish.isCoboundedUnder_ge)
  let U := limsup x atTop
  let L := liminf x atTop
  have hUL : U = g L := calc
    U = limsup (fun n => x (n+1)) atTop := (limsup_nat_add x 1).symm
    _ = _ := limsup_congr eqtail
    _ = _ := sup_add
    _ = g L := (hg.map_liminf_of_continuousAt x hgcont.continuousAt hxup.isCobounded_flip hxlo).symm
  have hLU : L = g U := calc
    L = liminf (fun n => x (n+1)) atTop := (liminf_nat_add x 1).symm
    _ = _ := liminf_congr eqtail
    _ = _ := inf_add
    _ = g U := (hg.map_limsup_of_continuousAt x hgcont.continuousAt hxup hxlo.isCobounded_flip).symm
  have hU : U ≤ 1/2 := limsup_le_of_le hxlo.isCobounded_flip tail
  have hL : L ≤ 1/2 := (liminf_le_limsup hxup hxlo).trans hU
  change U = min L (1/2)^2 - min L (1/2) at hUL
  change L = min U (1/2)^2 - min U (1/2) at hLU
  rw [min_eq_left hL] at hUL
  rw [min_eq_left hU] at hLU
  have fact : U^3 * (U-2) = 0 := by
    rw [hLU] at hUL
    linarith only [show (U^2-U)^2-(U^2-U)-U = U^3*(U-2) by ring, hUL]
  have hz : U = 0 := by
    rcases mul_eq_zero.mp fact with h | h
    · exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h
    · linarith
  have hlz : L = 0 := by simpa [hz] using hLU
  exact tendsto_of_le_liminf_of_limsup_le hlz.ge hz.le hxup hxlo

end MO338377

theorem OMA.solution : OMA.R_mo_338377_R1.H1 := by
  exact MO338377.quadratic_stability OMA.S_mo_338377.term
    (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n)
    rfl (fun _ => rfl) MO338377PrimeRatio.bounds MO338377PrimeRatio.tendsto_zero
