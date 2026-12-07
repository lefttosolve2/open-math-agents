import OMAReductions.R_oeis_a087670_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.A087670Composite

/-- Numerator evolution as long as the denominator `d` is retained. -/
def step (d u : ℕ) : ℕ := u * (u / d)

/-- Each of the first `k+1` numerators is coprime to `d`. -/
def Alive (d : ℕ) : ℕ → ℕ → Prop
  | 0, u => Nat.Coprime d u
  | k + 1, u => Nat.Coprime d u ∧ Alive d k (step d u)

instance aliveDecidable (d k u : ℕ) : Decidable (Alive d k u) := by
  induction k generalizing u with
  | zero => unfold Alive; infer_instance
  | succ k ih =>
    change Decidable (Nat.Coprime d u ∧ Alive d k (step d u))
    exact instDecidableAnd

theorem step_modEq {d k a b : ℕ} (h : a ≡ b [MOD d ^ (k + 1)]) :
    step d a ≡ step d b [MOD d ^ k] := by
  have ha := h.of_dvd (Nat.pow_dvd_pow d (Nat.le_succ k))
  have hdiv : a / d ≡ b / d [MOD d ^ k] := by
    change a % (d ^ (k + 1)) = b % (d ^ (k + 1)) at h
    rw [pow_succ] at h
    have h' := congrArg (· / d) h
    change (a / d) % (d ^ k) = (b / d) % (d ^ k)
    simpa only [Nat.mod_mul_left_div_self] using h'
  exact ha.mul hdiv

private theorem coprime_modEq {d a b : ℕ} (h : a ≡ b [MOD d]) :
    Nat.Coprime d a ↔ Nat.Coprime d b := by
  change a % d = b % d at h
  change Nat.gcd d a = 1 ↔ Nat.gcd d b = 1
  rw [Nat.gcd_rec d a, Nat.gcd_rec d b, h]

theorem alive_modEq {d k a b : ℕ} (h : a ≡ b [MOD d ^ (k + 1)]) :
    Alive d k a ↔ Alive d k b := by
  induction k generalizing a b with
  | zero =>
    apply coprime_modEq
    simpa only [Nat.zero_add, pow_one] using h
  | succ k ih =>
    have he := h.of_dvd (show d ∣ d ^ (k + 1 + 1) from dvd_pow_self d (by omega))
    change (Nat.Coprime d a ∧ Alive d k (step d a)) ↔
      (Nat.Coprime d b ∧ Alive d k (step d b))
    rw [coprime_modEq he, ih (step_modEq h)]

theorem alive_mod (d k u : ℕ) : Alive d k (u % d ^ (k + 1)) ↔ Alive d k u := by
  apply alive_modEq
  exact Nat.mod_mod _ _

theorem alive_iff_iterates (d k u : ℕ) :
    Alive d k u ↔ ∀ i ≤ k, Nat.Coprime d ((step d)^[i] u) := by
  induction k generalizing u with
  | zero =>
    simp only [Alive, Nat.le_zero, forall_eq, Function.iterate_zero_apply]
  | succ k ih =>
    change (Nat.Coprime d u ∧ Alive d k (step d u)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0, hs⟩ (i | i) hi
      · exact h0
      · rw [Function.iterate_succ_apply]
        exact hs i (by omega)
    · intro h
      refine ⟨h 0 (Nat.zero_le _), fun i hi => ?_⟩
      simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)

private def branch (d k : ℕ) (hd : 0 < d) (r : Fin d) (q : Fin (d^k)) : Fin (d^k) :=
  ⟨((r.val + d*q.val)*q.val) % d^k, Nat.mod_lt _ (pow_pos hd _)⟩

private theorem branch_injective (d k : ℕ) (hd : 0 < d) (r : Fin d)
    (hr : Nat.Coprime d r.val) : Function.Injective (branch d k hd r) := by
  intro a b hab
  have hmod : (r.val+d*a.val)*a.val ≡ (r.val+d*b.val)*b.val [MOD d^k] :=
    congrArg Fin.val hab
  let c := r.val + d*(a.val+b.val)
  have hc : Nat.Coprime d c :=
    (Nat.coprime_add_mul_left_right d r.val (a.val+b.val)).2 hr
  have hfactor : c*a.val ≡ c*b.val [MOD d^k] := by
    rw [show c*a.val = (r.val+d*a.val)*a.val + d*a.val*b.val by dsimp [c]; ring,
      show c*b.val = (r.val+d*b.val)*b.val + d*a.val*b.val by dsimp [c]; ring]
    exact hmod.add_right _
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (hc.pow_left k) hfactor).eq_of_lt_of_lt
    a.isLt b.isLt)

/-- A branch whose first digit is a unit permutes the residues at every depth. -/
noncomputable def branchEquiv (d k : ℕ) (hd : 0 < d) (r : Fin d) (hr : Nat.Coprime d r.val) :
    Fin (d^k) ≃ Fin (d^k) :=
  Equiv.ofBijective (branch d k hd r)
    ⟨branch_injective d k hd r hr, Finite.surjective_of_injective (branch_injective d k hd r hr)⟩

@[simp] theorem branchEquiv_apply_val (d k : ℕ) (hd : 0 < d) (r : Fin d)
    (hr : Nat.Coprime d r.val) (q : Fin (d^k)) :
    (branchEquiv d k hd r hr q).val = ((r.val + d*q.val)*q.val) % d^k := rfl

private abbrev UnitDigit (d : ℕ) := {r : Fin d // Nat.Coprime d r.val}

private abbrev Survivors (d k : ℕ) := {x : Fin (d ^ (k + 1)) // Alive d k x.val}

private def merge (d k : ℕ) : Fin (d ^ k) × Fin d ≃ Fin (d ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ d k).symm)

private theorem alive_merge {d : ℕ} (hd : 0 < d) (k : ℕ) (q : Fin (d ^ (k + 1))) (r : Fin d) :
    Alive d (k + 1) (merge d (k + 1) (q, r)).val ↔
      Nat.Coprime d r.val ∧ Alive d k (((r.val + d * q.val) * q.val) % d ^ (k + 1)) := by
  change (Nat.Coprime d (r.val + d*q.val) ∧ Alive d k (step d (r.val + d*q.val))) ↔ _
  rw [Nat.coprime_add_mul_left_right, step, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt r.isLt, zero_add, alive_mod]

private noncomputable def successorEquiv {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Survivors d (k + 1) ≃ UnitDigit d × Survivors d k where
  toFun u := by
    let b := (merge d (k + 1)).symm u.val
    have hb : merge d (k + 1) (b.1, b.2) = u.val := by
      rw [Prod.eta]
      exact (merge d (k + 1)).apply_symm_apply u.val
    have h := (alive_merge hd k b.1 b.2).1 (by rw [hb]; exact u.property)
    refine (⟨b.2, h.1⟩, ⟨branchEquiv d (k + 1) hd b.2 h.1 b.1, ?_⟩)
    rw [branchEquiv_apply_val]
    exact h.2
  invFun v := by
    let q := (branchEquiv d (k + 1) hd v.1.val v.1.property).symm v.2.val
    refine ⟨merge d (k + 1) (q, v.1.val), (alive_merge hd k q v.1.val).2 ⟨v.1.property, ?_⟩⟩
    have hq := (branchEquiv d (k + 1) hd v.1.val v.1.property).apply_symm_apply v.2.val
    rw [← branchEquiv_apply_val d (k + 1) hd v.1.val v.1.property q, hq]
    exact v.2.property
  left_inv u := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, Prod.eta, Equiv.apply_symm_apply]
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem digit_card (d : ℕ) : Nat.card (UnitDigit d) = d.totient := by
  let e : UnitDigit d ≃ {u : ℕ // u < d ∧ Nat.Coprime d u} :=
    { toFun := fun r => ⟨r.val.val, r.val.isLt, r.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.totient_eq_card_lt_and_coprime d).symm

/-- Exactly `φ(d)^(k+1)` classes modulo `d^(k+1)` have coprime numerators
before and after each of the first `k` updates. -/
theorem survivor_card {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Nat.card {u : Fin (d ^ (k + 1)) // Alive d k u.val} = d.totient ^ (k + 1) := by
  induction k with
  | zero =>
    let e := (finCongr (pow_one d)).subtypeEquiv (p := fun u => Alive d 0 u.val)
      (q := fun u => Nat.Coprime d u.val) (fun _ => Iff.rfl)
    exact (Nat.card_congr e).trans (by rw [digit_card d, pow_one])
  | succ k ih =>
    rw [Nat.card_congr (successorEquiv hd k), Nat.card_prod, digit_card d, ih]
    exact (pow_succ' _ _).symm

end OMA.A087670Composite

namespace OMA.A087670Composite

open Filter Topology

/-- Every fixed-denominator iterate has numerator coprime to d. -/
def Never (d u : ℕ) : Prop := ∀ k, Alive d k u

private theorem initial_bound {d : ℕ} (hd : 1 < d) (k N : ℕ) :
    Nat.card {u : Fin N // Never d u.val} ≤ (N / d^(k+1) + 1) * d.totient^(k+1) := by
  let M := d^(k+1)
  have hd0 : 0 < d := by omega
  have hM : 0 < M := pow_pos hd0 _
  let f (u : {u : Fin N // Never d u.val}) :
      Fin (N/M+1) × {r : Fin M // Alive d k r.val} :=
    (⟨u.val.val / M, Nat.lt_succ_of_le (Nat.div_le_div_right u.val.isLt.le)⟩,
      ⟨⟨u.val.val % M, Nat.mod_lt _ hM⟩, (alive_mod d k u.val.val).mpr (u.property k)⟩)
  have hfinj : Function.Injective f := by
    intro a b hab
    have hdiv : a.val.val / M = b.val.val / M :=
      congrArg (fun (t : Fin (N/M+1) × {r : Fin M // Alive d k r.val}) => t.1.val) hab
    have hmod : a.val.val % M = b.val.val % M :=
      congrArg (fun (t : Fin (N/M+1) × {r : Fin M // Alive d k r.val}) => t.2.val.val) hab
    apply Subtype.ext
    apply Fin.ext
    calc
      a.val.val = a.val.val % M + M * (a.val.val / M) := (Nat.mod_add_div _ _).symm
      _ = b.val.val % M + M * (b.val.val / M) := by rw [hmod, hdiv]
      _ = b.val.val := Nat.mod_add_div _ _
  have hle := Nat.card_le_card_of_injective f hfinj
  change _ ≤ Nat.card (Fin (N/M+1) × {r : Fin M // Alive d k r.val}) at hle
  rw [Nat.card_prod, Nat.card_fin,
    show Nat.card {r : Fin M // Alive d k r.val} = d.totient^(k+1) from survivor_card hd0 k] at hle
  exact hle

/-- Numerators that retain a fixed denominator forever have natural density zero. -/
theorem never_density_zero {d : ℕ} (hd : 1 < d) :
    Tendsto (fun N : ℕ => (Nat.card {u : Fin N // Never d u.val} : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
  intro ε hε
  have hεhalf : 0 < ε/2 := by positivity
  let ρ : ℝ := (d.totient : ℝ) / (d : ℝ)
  have hd0 : 0 < d := by omega
  have hdℝ : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := (div_lt_iff₀ hdℝ).mpr (by
    rw [one_mul]
    exact_mod_cast (show d.totient < d from Nat.totient_lt d hd))
  have hlim : Tendsto (fun k : ℕ => ρ^(k+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ρ
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε/2) hεhalf)
  have hsmall : ρ^(k+1) < ε/2 := hk k le_rfl
  let M : ℕ := d^(k+1)
  let B : ℕ := d.totient^(k+1)
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M from pow_pos hd0 _)
  have hratio : (B : ℝ) / M = ρ^(k+1) := by
    dsimp [B, M, ρ]
    rw [Nat.cast_pow, Nat.cast_pow, div_pow]
  have htail : Tendsto (fun n : ℕ => (B : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)
  filter_upwards [(tendsto_order.1 htail).2 (ε/2) hεhalf, eventually_ge_atTop (1 : ℕ)]
    with n hn hn₁
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv : ((n/M : ℕ) : ℝ) ≤ (n : ℝ)/M :=
    (le_div_iff₀ hM).mpr (by exact_mod_cast Nat.div_mul_le_self n M)
  have hbound :
      (Nat.card {u : Fin n // Never d u.val} : ℝ) ≤ (((n/M : ℕ) : ℝ) + 1) * B := by
    exact_mod_cast initial_bound hd k n
  calc
    _ ≤ ((((n/M : ℕ) : ℝ) + 1) * B) / n := div_le_div_of_nonneg_right hbound hn0.le
    _ ≤ (((n : ℝ)/M + 1) * B) / n := by gcongr
    _ = (B : ℝ)/M + (B : ℝ)/n := by field_simp [hM.ne', hn0.ne']
    _ = ρ^(k+1) + (B : ℝ)/n := by rw [hratio]
    _ < ε := by linarith

end OMA.A087670Composite

namespace OMA.A087670Composite

private theorem detect (d u : ℕ) (hd : 1 < d) (hcop : Nat.Coprime u d)
    (hbad : ¬ ∀ i ≤ d, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) u) d) :
    ∃ t : ℕ, 1 < Nat.gcd d (((fun v : ℕ => v*(v/d))^[t] u)/d) := by
  by_contra! h
  have preserved (i : ℕ) : Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) u) d := by
    induction i with
    | zero => exact hcop
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let a := ((fun v : ℕ => v*(v/d))^[i]) u
      change Nat.Coprime (a * (a/d)) d
      have hg := Nat.gcd_pos_of_pos_left (a/d) (show 0 < d by omega)
      have heq : Nat.Coprime d (a/d) := by
        change Nat.gcd d (a/d) = 1
        have hh : Nat.gcd d (a/d) ≤ 1 := h i
        omega
      exact Nat.coprime_mul_iff_left.mpr ⟨ih, heq.symm⟩
  exact hbad (fun i _ => preserved i)

theorem solution : OMA.R_oeis_a087670_R1_H2_R1_H2_R1.H1 := by
  refine ⟨detect, ?_⟩
  intro d k hd
  have hiff (r : Fin (d^(k+1))) :
      (∀ i ≤ k, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) r.val) d) ↔
        Alive d k r.val := by
    rw [alive_iff_iterates]
    change (∀ i ≤ k, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) r.val) d) ↔
      ∀ i ≤ k, Nat.Coprime d (((fun v : ℕ => v*(v/d))^[i]) r.val)
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight hiff)).trans (survivor_card (by omega) k)

end OMA.A087670Composite

theorem OMA.solution : OMA.R_oeis_a087670_R1_H2_R1_H2_R1.H1 :=
  OMA.A087670Composite.solution
