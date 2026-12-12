import OMAStatements.S_mo_193845
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-
Crux
∀ (G : Type) [Group G] (x y a b c d τ σ : G),
  SatisfiesYRelators x y a b c d τ σ →
    x = 1 ∧ y = 1 ∧ comm a b = 1 ∧ comm c d = 1

The cross-commutation relators make the two commutators commute.
The linking relators then give x = comm c d * (comm a b)⁻¹ and y = comm a b,
so x and y commute. The first relator gives x = y⁻¹ * y⁻¹, and substituting
this into the second relator gives y⁻¹ = 1.
-/

namespace OMA.S_mo_193845

private theorem comm_eq_one_iff {G : Type} [Group G] (a b : G) :
    comm a b = 1 ↔ a * b = b * a := by
  constructor
  · intro h
    have hab : a * b * a⁻¹ = b := mul_inv_eq_one.mp h
    calc
      a * b = (a * b * a⁻¹) * a := by group
      _ = b * a := by rw [hab]
  · intro h
    simp [comm, h, mul_assoc]

private theorem y_relators {G : Type} [Group G] (x y a b c d τ σ : G) :
    SatisfiesYRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
        a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
        b * c = c * b ∧ b * d = d * b ∧ c * d = d * c) := by
  constructor
  · rintro ⟨hfirst, hsecond, hac, had, hbc, hbd, hx, hy, hτ, hσ⟩
    have hac' : Commute a c := (comm_eq_one_iff a c).mp hac
    have had' : Commute a d := (comm_eq_one_iff a d).mp had
    have hbc' : Commute b c := (comm_eq_one_iff b c).mp hbc
    have hbd' : Commute b d := (comm_eq_one_iff b d).mp hbd
    have commute_comm {u : G} (huc : Commute u c) (hud : Commute u d) :
        Commute u (comm c d) :=
      ((huc.mul_right hud).mul_right huc.inv_right).mul_right hud.inv_right
    let k := comm a b
    let l := comm c d
    have hal : Commute a l := commute_comm hac' had'
    have hbl : Commute b l := commute_comm hbc' hbd'
    have hkl : Commute k l :=
      ((hal.mul_left hbl).mul_left hal.inv_left).mul_left hbl.inv_left
    have hxk : x * k = l := mul_inv_eq_one.mp (by simpa [hτ, k, l] using hx)
    have hyk : y * k = k * k := mul_inv_eq_one.mp (by simpa [hσ, k] using hy)
    have hx' : x = l * k⁻¹ := by
      calc
        x = (x * k) * k⁻¹ := by group
        _ = l * k⁻¹ := by rw [hxk]
    have hy' : y = k := mul_right_cancel hyk
    have hxy : Commute x y := by
      rw [hx', hy']
      exact (hkl.mul_right (Commute.refl k).inv_right).symm
    have hfirst' : x * y * y = 1 := by
      calc
        x * y * y = x * (y * x) * x⁻¹ * y := by group
        _ = x * x * y * x⁻¹ * y := by rw [← hxy.eq, mul_assoc x x y]
        _ = 1 := hfirst
    have hx'' : x = y⁻¹ * y⁻¹ := by
      calc
        x = (x * y * y) * y⁻¹ * y⁻¹ := by group
        _ = y⁻¹ * y⁻¹ := by simp [hfirst']
    have hy_inv : y⁻¹ = 1 := by
      calc
        y⁻¹ = (y⁻¹ * y⁻¹) * y * y * y * y * (y⁻¹ * y⁻¹) * y⁻¹ := by group
        _ = 1 := by simpa only [hx''] using hsecond
    have hy_one : y = 1 := inv_eq_one.mp hy_inv
    have hx_one : x = 1 := by simpa [hy_one] using hx''
    have hk_one : k = 1 := hy'.symm.trans hy_one
    have hl_one : l = 1 := by simpa [hx_one, hk_one] using hxk.symm
    exact ⟨hx_one, hy_one, hτ, hσ, (comm_eq_one_iff a b).mp hk_one,
      hac'.eq, had'.eq, hbc'.eq, hbd'.eq, (comm_eq_one_iff c d).mp hl_one⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hab, hac, had, hbc, hbd, hcd⟩
    simp [SatisfiesYRelators, (comm_eq_one_iff a b).mpr hab, (comm_eq_one_iff a c).mpr hac,
      (comm_eq_one_iff a d).mpr had, (comm_eq_one_iff b c).mpr hbc, (comm_eq_one_iff b d).mpr hbd,
      (comm_eq_one_iff c d).mpr hcd]

private theorem finite_orbit_zero (G : Type) [Group G] (h : G) (hh : HasInfiniteOrder h)
    (f : G → Int) (hf : FinSupported f) (hinv : ∀ g : G, f (g * h⁻¹) = f g)
    (g : G) : f g = 0 := by
  classical
  obtain ⟨supp, hsupp⟩ := hf
  by_contra hg
  have step (u : G) : f (u * h) = f u := by
    simpa [mul_assoc] using (hinv (u * h)).symm
  have horbit (n : Nat) : f (g * h ^ n) = f g := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← mul_assoc, step, ih]
  let orbit (n : Nat) : {x // x ∈ supp.toFinset} :=
    ⟨g * h ^ n, List.mem_toFinset.mpr (hsupp _ ((horbit n).symm ▸ hg))⟩
  have no_lt {m n : Nat} (hlt : m < n) (he : h ^ m = h ^ n) : False := by
    have hadd : m + (n - m) = n := by omega
    have hpow : h ^ m * h ^ (n - m) = h ^ m * 1 := by
      rw [← pow_add, hadd, mul_one, he]
    exact hh (n - m) (by omega) (mul_left_cancel hpow)
  have hinj : Function.Injective orbit := by
    intro m n he
    have hp : h ^ m = h ^ n := mul_left_cancel (congrArg Subtype.val he)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_lt hlt hp
    · exact no_lt hgt hp.symm
  letI := Finite.of_injective orbit hinj
  exact not_finite Nat

private theorem additive_relations (M : Type) [AddCommGroup M] (c₁ c₂ : M)
    (h₁ : c₁ + (c₂ + c₂) = 0) (h₂ : (c₁ + c₁) + (c₂ + c₂ + c₂) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc₂ : c₂ = 0 := by
    calc
      c₂ = (c₁ + (c₂ + c₂)) + (c₁ + (c₂ + c₂)) -
          ((c₁ + c₁) + (c₂ + c₂ + c₂)) := by abel
      _ = 0 := by simp [h₁, h₂]
  exact ⟨by simpa [hc₂] using h₁, hc₂⟩

private theorem exponent_surjective (w : Fin 2 → Int) : ∃ c : Fin 2 → Int, expSumP c = w := by
  refine ⟨fun i => if i = 0 then -3 * w 0 + 2 * w 1 else 2 * w 0 - w 1, ?_⟩
  funext i
  fin_cases i
  · change (-3 * w 0 + 2 * w 1) + 2 * (2 * w 0 - w 1) = w 0
    omega
  · change 2 * (-3 * w 0 + 2 * w 1) + 3 * (2 * w 0 - w 1) = w 1
    omega

private theorem exponent_injective (c₁ c₂ : Fin 2 → Int) (h : expSumP c₁ = expSumP c₂) :
    c₁ = c₂ := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  change c₁ 0 + 2 * c₁ 1 = c₂ 0 + 2 * c₂ 1 at h₀
  change 2 * c₁ 0 + 3 * c₁ 1 = 2 * c₂ 0 + 3 * c₂ 1 at h₁
  funext i
  fin_cases i
  · change c₁ 0 = c₂ 0
    omega
  · change c₁ 1 = c₂ 1
    omega

private theorem kerY_injective (u₁ u₂ : Fin 6 → Int) (h : kerYParam u₁ = kerYParam u₂) :
    u₁ = u₂ := by
  funext i
  have hi := congrFun h (Fin.castLE (show 6 ≤ 10 by decide) i)
  fin_cases i <;> exact hi

private theorem kerY_param (v : Fin 10 → Int) :
    (∀ i : Fin 8, bdY v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerYParam u := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    change v 0 + 2 * v 1 + v 6 = 0 at h₀
    change 2 * v 0 + 3 * v 1 + v 7 = 0 at h₁
    refine ⟨fun i => v (Fin.castLE (by decide) i), ?_⟩
    funext i
    fin_cases i <;> try rfl
    · change v 6 = -(v 0 + 2 * v 1)
      omega
    · change v 7 = -(2 * v 0 + 3 * v 1)
      omega
    · exact h 6
    · exact h 7
  · rintro ⟨u, rfl⟩ i
    fin_cases i <;> first | rfl | exact Int.add_right_neg _

private theorem bdZ_surjective (w : Fin 8 → Int) : ∃ v : Fin 14 → Int, bdZ v = w := by
  let v : Fin 14 → Int := fun i =>
    match i.val with
    | 6 => w 0
    | 7 => w 1
    | 8 => w 6
    | 9 => w 7
    | 10 => w 2
    | 11 => w 3
    | 12 => w 4
    | 13 => w 5
    | _ => 0
  refine ⟨v, ?_⟩
  funext i
  fin_cases i <;> first | rfl | exact Int.zero_add _

private theorem kerZ_injective (u₁ u₂ : Fin 6 → Int) (h : kerZParam u₁ = kerZParam u₂) :
    u₁ = u₂ := by
  funext i
  have hi := congrFun h (Fin.castLE (show 6 ≤ 14 by decide) i)
  fin_cases i <;> exact hi

private theorem kerZ_param (v : Fin 14 → Int) :
    (∀ i : Fin 8, bdZ v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerZParam u := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    change v 0 + 2 * v 1 + v 6 = 0 at h₀
    change 2 * v 0 + 3 * v 1 + v 7 = 0 at h₁
    refine ⟨fun i => v (Fin.castLE (by decide) i), ?_⟩
    funext i
    fin_cases i <;> try rfl
    · change v 6 = -(v 0 + 2 * v 1)
      omega
    · change v 7 = -(2 * v 0 + 3 * v 1)
      omega
    · exact h 6
    · exact h 7
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
  · rintro ⟨u, rfl⟩ i
    fin_cases i <;> first | rfl | exact Int.add_right_neg _

end OMA.S_mo_193845

open OMA.S_mo_193845

theorem OMA.solution : type_of% @OMA.S_mo_193845.main := by
  refine ⟨?_, ?_, ⟨finite_orbit_zero, additive_relations⟩, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      exponent_surjective, exponent_injective⟩
  · intro G _ x y a b c d τ σ
    refine ⟨y_relators x y a b c d τ σ, ?_⟩
    constructor
    · rintro ⟨hY, ha, hb, hc, hd⟩
      obtain ⟨hx, hy, hτ, hσ, _⟩ := (y_relators x y a b c d τ σ).mp hY
      exact ⟨hx, hy, ha, hb, hc, hd, hτ, hσ⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp [SatisfiesZRelators, SatisfiesYRelators, OMA.S_mo_193845.comm]
  · refine ⟨kerY_injective, kerY_param, ?_, bdZ_surjective, kerZ_injective, kerZ_param, ?_⟩
    · intro v h
      exact ⟨h 6, h 7⟩
    · let u : Fin 6 → Int := fun _ => 1
      refine ⟨kerZParam u, (kerZ_param _).mpr ⟨u, rfl⟩, ?_⟩
      intro h
      have h₀ := congrFun h (0 : Fin 14)
      change (1 : Int) = 0 at h₀
      omega
  · constructor
    · intro P₂ H₂ P₃ H₃ _ _ _ h₂ h₃ g_pi g_H h₃zero hinj hGzero hcomm hpi α
      apply hinj
      rw [hcomm, hpi, h₃zero, hGzero]
    · intro m n bd hlin r₀ a₀ w he hw
      let e : Fin m → Int := fun j => if j = r₀ then 1 else 0
      refine ⟨fun j => e j - 2 * w j, ?_, ?_⟩
      · intro i
        have hei : bd e i = if i = a₀ then 2 else 0 := he i
        rw [hlin e w 2 i, hei, hw i]
        by_cases hi : i = a₀ <;> simp [hi]
      · simp only [e, if_pos rfl]
        omega
