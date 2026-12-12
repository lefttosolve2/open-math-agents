import OMAStatements.S_mo_224548

namespace OMA.P_mo_224548

open OMA.S_mo_224548

/-!
## Part 1: Szudzik Pairing & Fuel-Monotonicity of `evalM`
-/

private theorem sqrt_between {s z : Nat} (h1 : s * s ≤ z) (h2 : z < (s + 1) * (s + 1)) :
    Nat.sqrt z = s := by
  have hle : Nat.sqrt z * Nat.sqrt z ≤ z := Nat.sqrt_le z
  have hlt : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := Nat.lt_succ_sqrt z
  cases Nat.lt_or_ge (Nat.sqrt z) s with
  | inl h =>
      have hsucc : Nat.sqrt z + 1 ≤ s := h
      have hsq : (Nat.sqrt z + 1) * (Nat.sqrt z + 1) ≤ s * s := Nat.mul_le_mul hsucc hsucc
      omega
  | inr hge =>
      cases Nat.lt_or_ge s (Nat.sqrt z) with
      | inl h =>
          have hsucc : s + 1 ≤ Nat.sqrt z := h
          have hsq : (s + 1) * (s + 1) ≤ Nat.sqrt z * Nat.sqrt z := Nat.mul_le_mul hsucc hsucc
          omega
      | inr hle2 => omega

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  cases Nat.lt_or_ge a b with
  | inl hlt =>
      simp only [hlt, ↓reduceIte]
      have h1 : b * b ≤ b * b + a := Nat.le_add_right _ _
      have h2 : b * b + a < (b + 1) * (b + 1) := by
        have hexp : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
      have hs : Nat.sqrt (b * b + a) = b := sqrt_between h1 h2
      simp only [hs, Nat.add_sub_cancel_left, hlt, ↓reduceIte]
  | inr hge =>
      have hnot : ¬ a < b := by omega
      simp only [hnot, ↓reduceIte]
      have h1 : a * a ≤ a * a + a + b := by omega
      have h2 : a * a + a + b < (a + 1) * (a + 1) := by
        have hexp : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
      have hs : Nat.sqrt (a * a + a + b) = a := sqrt_between h1 h2
      have hr : a * a + a + b - a * a = a + b := by omega
      have hnr : ¬ a + b < a := by omega
      simp only [hs, hr, hnr, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair
  cases Nat.lt_or_ge a b with
  | inl hlt =>
      simp only [hlt, ↓reduceIte]
      have hpos : 1 ≤ b := by omega
      have hsq : b ≤ b * b := Nat.le_mul_of_pos_right b hpos
      omega
  | inr hge =>
      have hnot : ¬ a < b := by omega
      simp only [hnot, ↓reduceIte]
      omega

private theorem runBase_mono (base : Nat → Nat → Nat → Option Nat) (p x : Nat) :
    ∀ {t₁ t₂ v : Nat}, t₁ ≤ t₂ → runBase base p x t₁ = some v → runBase base p x t₂ = some v := by
  intro t₁ t₂ v hle h
  induction hle with
  | refl => exact h
  | step _ ih =>
      simp only [runBase, ih]

private theorem evalM_mono_step (base : Nat → Nat → Nat → Option Nat) :
    ∀ (t p x v : Nat), evalM base p x t = some v → evalM base p x (t + 1) = some v := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro p x v h
      cases t with
      | zero =>
          rw [evalM] at h
          cases h
      | succ t =>
          rw [evalM] at h
          rw [evalM]
          dsimp only at h ⊢
          rcases Decidable.em (p % 4 = 0) with h0 | h0
          · simp only [h0, ↓reduceIte] at h ⊢
            exact runBase_mono base (p / 4) x (Nat.le_succ t) h
          · simp only [h0, ↓reduceIte] at h ⊢
            rcases Decidable.em (p % 4 = 1) with h1 | h1
            · simp only [h1, ↓reduceIte] at h ⊢
              cases hB : evalM base (p / 4) x t with
              | none =>
                  simp only [hB] at h
                  cases h
              | some B =>
                  simp only [hB] at h
                  have hB' : evalM base (p / 4) x (t + 1) = some B :=
                    ih t (Nat.lt_succ_self t) (p / 4) x B hB
                  rw [hB']
                  dsimp only
                  rcases Decidable.em (B + 1 ≤ t) with hle | hle
                  · have hle' : B + 1 ≤ t + 1 := Nat.le_succ_of_le hle
                    simp only [hle, ↓reduceDIte] at h
                    simp only [hle', ↓reduceDIte]
                    exact h
                  · simp only [hle, ↓reduceDIte] at h
                    cases h
            · simp only [h1, ↓reduceIte] at h ⊢
              rcases Decidable.em (p % 4 = 2) with h2 | h2
              · simp only [h2, ↓reduceIte] at h ⊢
                let pv := (unpair (p / 4)).1
                let kw := (unpair (unpair (p / 4)).2).1
                let kt := (unpair (unpair (p / 4)).2).2
                let W := 2 ^ (x ^ kw + kw)
                let V := x ^ kt + kt
                rcases Decidable.em (V ≤ t ∧ W * (V + 1) ≤ t) with hWV | hWV
                · have hWV' : V ≤ t + 1 ∧ W * (V + 1) ≤ t + 1 :=
                    ⟨Nat.le_succ_of_le hWV.1, Nat.le_succ_of_le hWV.2⟩
                  have hmin1 : Nat.min V t = V := Nat.min_eq_left hWV.1
                  have hmin2 : Nat.min V (t + 1) = V := Nat.min_eq_left hWV'.1
                  dsimp only [pv, kw, kt, W, V] at hWV hWV' hmin1 hmin2
                  simp only [hWV.1, hWV.2, and_self, ↓reduceDIte] at h
                  simp only [hWV'.1, hWV'.2, and_self, ↓reduceDIte]
                  simpa only [hmin1, hmin2] using h
                · dsimp only [pv, kw, kt, W, V] at hWV
                  simp only [hWV, ↓reduceDIte] at h
                  cases h
              · simp only [h2, ↓reduceIte] at h ⊢
                let pv := (unpair (p / 4)).1
                let kw := (unpair (p / 4)).2
                let a := (unpair x).1
                let w := (unpair x).2
                let y := pair a (a * a)
                rcases Decidable.em (w < 2 ^ (y ^ kw + kw)) with hw | hw
                · dsimp only [pv, kw, a, w, y] at hw
                  simp only [hw, ↓reduceIte] at h ⊢
                  exact ih t (Nat.lt_succ_self t) pv (pair y w) v h
                · dsimp only [pv, kw, a, w, y] at hw
                  simp only [hw, ↓reduceIte] at h ⊢
                  exact h

private theorem evalM_mono (base : Nat → Nat → Nat → Option Nat) (p x : Nat)
    {t₁ t₂ v : Nat} (hle : t₁ ≤ t₂) (h : evalM base p x t₁ = some v) :
    evalM base p x t₂ = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalM_mono_step base _ p x v ih

/-!
## Part 2: Hartmanis–Stearns Time Hierarchy Theorem
-/

private theorem diag_eval (base : Nat → Nat → Nat → Option Nat) {T : Nat → Nat} {pT : Nat}
    (hpT : ∀ x, evalM base pT x (T x) = some (T x)) (x : Nat) :
    evalM base (4 * pT + 1) x (T x + 2) =
      match evalM base (unpair x).1 x (T x) with
      | some v => some (if v % 2 = 1 then 0 else 1)
      | none => some 0 := by
  rw [evalM]
  have hmod : (4 * pT + 1) % 4 = 1 := by omega
  have hdiv : (4 * pT + 1) / 4 = pT := by omega
  have hpT' : evalM base pT x (T x + 1) = some (T x) :=
    evalM_mono base pT x (Nat.le_succ (T x)) (hpT x)
  simp only [hmod, hdiv, hpT', Nat.le_refl, ↓reduceDIte]
  rfl

private theorem diag_in_dtime (base : Nat → Nat → Nat → Option Nat) {T : Nat → Nat} {pT : Nat}
    (hpT : ∀ x, evalM base pT x (T x) = some (T x)) :
    InDTIME base (fun n => T n + 2)
      (fun x => ∃ v, evalM base (4 * pT + 1) x (T x + 2) = some v ∧ v % 2 = 1) := by
  refine ⟨4 * pT + 1, fun x => ?_⟩
  have h := diag_eval base hpT x
  cases hm : evalM base (unpair x).1 x (T x) with
  | none =>
      rw [hm] at h
      exact ⟨0, h, ⟨fun ⟨v, hv, hodd⟩ => by
        have : v = 0 := Option.some.inj (hv.symm.trans h)
        omega, fun h0 => ⟨0, h, h0⟩⟩⟩
  | some v₀ =>
      rw [hm] at h
      let out := if v₀ % 2 = 1 then 0 else 1
      exact ⟨out, h, ⟨fun ⟨v, hv, hodd⟩ => by
        have : v = out := Option.some.inj (hv.symm.trans h)
        rw [← this]
        exact hodd, fun hout => ⟨out, h, hout⟩⟩⟩

private theorem diag_contradiction (base : Nat → Nat → Nat → Option Nat) {T : Nat → Nat} {pT : Nat}
    (hpT : ∀ x, evalM base pT x (T x) = some (T x)) {f : Nat → Nat} {q y : Nat}
    (hdom : f (pair q y) ≤ T (pair q y))
    (hq : ∀ x, ∃ v, evalM base q x (f x) = some v ∧
      ((∃ w, evalM base (4 * pT + 1) x (T x + 2) = some w ∧ w % 2 = 1) ↔ v % 2 = 1)) :
    False := by
  let x := pair q y
  rcases hq x with ⟨vq, hvq, hiff⟩
  have hvqT : evalM base q x (T x) = some vq := evalM_mono base q x hdom hvq
  have hdiag := diag_eval base hpT x
  have hunp : (unpair x).1 = q := by
    dsimp only [x]
    rw [unpair_pair]
  rw [hunp, hvqT] at hdiag
  rcases Decidable.em (vq % 2 = 1) with hodd | heven
  · rcases hiff.2 hodd with ⟨w, hw, hwodd⟩
    have : w = (if vq % 2 = 1 then 0 else 1) := Option.some.inj (hw.symm.trans hdiag)
    simp only [hodd, ↓reduceIte] at this
    omega
  · have hL : ∃ w, evalM base (4 * pT + 1) x (T x + 2) = some w ∧ w % 2 = 1 := by
      refine ⟨if vq % 2 = 1 then 0 else 1, hdiag, ?_⟩
      simp only [heven, ↓reduceIte]
    exact heven (hiff.1 hL)

private theorem time_hierarchy (base : Nat → Nat → Nat → Option Nat) (T f : Nat → Nat)
    (hT : TimeConstructible base T)
    (hdom : ∀ q : Nat, ∃ y : Nat, f (pair q y) ≤ T (pair q y)) :
    ∃ L, InDTIME base (fun n => T n + 2) L ∧ ¬ InDTIME base f L := by
  rcases hT with ⟨pT, hpT⟩
  refine ⟨fun x => ∃ v, evalM base (4 * pT + 1) x (T x + 2) = some v ∧ v % 2 = 1,
          diag_in_dtime base hpT, fun ⟨q, hq⟩ => ?_⟩
  rcases hdom q with ⟨y, hy⟩
  exact diag_contradiction base hpT hy hq

private theorem superpoly_not_in_P (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat)
    (hT : TimeConstructible base T) (hSP : SuperPoly T) :
    ∃ L, InDTIME base (fun n => T n + 2) L ∧ ¬ InP base L := by
  rcases hT with ⟨pT, hpT⟩
  refine ⟨fun x => ∃ v, evalM base (4 * pT + 1) x (T x + 2) = some v ∧ v % 2 = 1,
          diag_in_dtime base hpT, fun ⟨k, c, q, hq⟩ => ?_⟩
  rcases hSP k c with ⟨N, hN⟩
  have hle : (pair q N) ^ k + c ≤ T (pair q N) := hN (pair q N) (le_pair_right q N)
  exact diag_contradiction base hpT hle hq

/-!
## Part 3: MO 224548 Consequences & Unconditional `NP ⊆ EXP`
-/

private theorem scanWitness_iff (chk : Nat → Option Nat) :
    ∀ W : Nat,
      (scanWitness chk W = 0 ∨ scanWitness chk W = 1) ∧
      (scanWitness chk W = 1 ↔ ∃ w, w < W ∧ ∃ v, chk w = some v ∧ v % 2 = 1)
  | 0 => ⟨Or.inl rfl, ⟨fun h => (by cases h), fun ⟨_, hw, _⟩ => (by omega)⟩⟩
  | W + 1 => by
      rcases scanWitness_iff chk W with ⟨h01, hiff⟩
      simp only [scanWitness]
      cases hc : chk W with
      | none =>
          refine ⟨h01, ⟨fun h => ?_, fun ⟨w, hw, v, hv, hodd⟩ => ?_⟩⟩
          · rcases hiff.1 h with ⟨w, hw, v, hv, hodd⟩
            exact ⟨w, Nat.lt_succ_of_lt hw, v, hv, hodd⟩
          · cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with
            | inl hlt => exact hiff.2 ⟨w, hlt, v, hv, hodd⟩
            | inr heq =>
                subst heq
                rw [hc] at hv
                cases hv
      | some v₀ =>
          rcases Decidable.em (v₀ % 2 = 1) with hodd | heven
          · simp only [hodd, ↓reduceIte]
            exact ⟨Or.inr trivial, ⟨fun _ => ⟨W, Nat.lt_succ_self W, v₀, hc, hodd⟩, fun _ => trivial⟩⟩
          · simp only [heven, ↓reduceIte]
            refine ⟨h01, ⟨fun h => ?_, fun ⟨w, hw, v, hv, hodd⟩ => ?_⟩⟩
            · rcases hiff.1 h with ⟨w, hw, v, hv, hodd⟩
              exact ⟨w, Nat.lt_succ_of_lt hw, v, hv, hodd⟩
            · cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with
              | inl hlt => exact hiff.2 ⟨w, hlt, v, hv, hodd⟩
              | inr heq =>
                  subst heq
                  rw [hc] at hv
                  have : v = v₀ := Option.some.inj hv.symm
                  rw [this] at hodd
                  exact False.elim (heven hodd)

private theorem succ_le_two_pow : ∀ a : Nat, a + 1 ≤ 2 ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => by
      have ih := succ_le_two_pow a
      have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem exp_bound_np (x kw kt : Nat) :
    x ^ kt + kt ≤ 2 ^ (x ^ (kw + kt + 4) + (kw + kt + 4)) - 1 ∧
    2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ 2 ^ (x ^ (kw + kt + 4) + (kw + kt + 4)) - 1 := by
  let k := kw + kt + 4
  have hexp_le : x ^ kw + kw + (x ^ kt + kt) + 1 ≤ x ^ k + k := by
    cases x with
    | zero =>
        have h1 : 0 ^ kw ≤ 1 := by cases kw <;> simp
        have h2 : 0 ^ kt ≤ 1 := by cases kt <;> simp
        have h3 : 0 ^ (kw + kt + 4) = 0 := Nat.zero_pow (by omega)
        dsimp only [k]
        rw [h3]
        omega
    | succ x' =>
        cases x' with
        | zero =>
            simp only [Nat.zero_add, Nat.one_pow]
            dsimp only [k]
            omega
        | succ x'' =>
            let n := x'' + 1 + 1
            have hn2 : 2 ≤ n := by dsimp only [n]; omega
            have h1 : n ^ kw ≤ n ^ (kw + kt) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_add_right kw kt)
            have h2 : n ^ kt ≤ n ^ (kw + kt) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_add_left kt kw)
            have h3 : n ^ (kw + kt) + n ^ (kw + kt) ≤ n ^ (kw + kt + 1) := by
              rw [Nat.pow_succ]
              have hmul : n ^ (kw + kt) * 2 ≤ n ^ (kw + kt) * n :=
                Nat.mul_le_mul_left _ hn2
              omega
            have h4 : n ^ (kw + kt + 1) ≤ n ^ k :=
              Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)
            dsimp only [n, k] at h1 h2 h3 h4 ⊢
            omega
  have hmul : 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := by
    have hpow : 2 ^ (x ^ kw + kw + (x ^ kt + kt)) =
        2 ^ (x ^ kw + kw) * 2 ^ (x ^ kt + kt) := Nat.pow_add _ _ _
    rw [hpow]
    exact Nat.mul_le_mul_left _ (succ_le_two_pow (x ^ kt + kt))
  have hsucc : 2 ^ (x ^ kw + kw + (x ^ kt + kt)) + 1 ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) := by
    have hpow : 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) =
        2 ^ (x ^ kw + kw + (x ^ kt + kt)) + 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := by
      rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := Nat.pow_pos (by decide)
    omega
  have hmono : 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) ≤ 2 ^ (x ^ k + k) :=
    Nat.pow_le_pow_right (by decide) hexp_le
  have hposW : 1 ≤ 2 ^ (x ^ kw + kw) := Nat.pow_pos (by decide)
  have hV_le : x ^ kt + kt + 1 ≤ 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) :=
    Nat.le_mul_of_pos_left _ hposW
  dsimp only [k] at hmono ⊢
  omega

private theorem inNP_implies_inEXP (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop)
    (hNP : InNP base L) : InEXP base L := by
  rcases hNP with ⟨pv, kw, kt, _, hiff⟩
  let k := kw + kt + 4
  let p := 4 * pair pv (pair kw kt) + 2
  refine ⟨k, p, fun x => ?_⟩
  let T := 2 ^ (x ^ k + k)
  have hTpos : 1 ≤ T := Nat.pow_pos (by decide)
  have hTeq : T = (T - 1) + 1 := by omega
  have hbd := exp_bound_np x kw kt
  have hWV : x ^ kt + kt ≤ T - 1 ∧ 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ T - 1 := by
    dsimp only [T, k]
    exact hbd
  have hev : evalM base p x T =
      some (scanWitness (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw))) := by
    rw [hTeq, evalM]
    have hmod : p % 4 = 2 := by dsimp only [p]; omega
    have hdiv : p / 4 = pair pv (pair kw kt) := by dsimp only [p]; omega
    simp only [hmod, hdiv, unpair_pair]
    have hmin : Nat.min (x ^ kt + kt) (T - 1) = x ^ kt + kt := Nat.min_eq_left hWV.1
    have h0ne : ¬ (2 : Nat) = 0 := by decide
    have h1ne : ¬ (2 : Nat) = 1 := by decide
    simp only [h0ne, h1ne, ↓reduceIte, hWV.1, hWV.2, and_self, ↓reduceDIte, hmin]
  let out := scanWitness (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw))
  refine ⟨out, hev, ?_⟩
  rcases scanWitness_iff (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw)) with
    ⟨h01, hsw⟩
  have hmod1 : out % 2 = 1 ↔ out = 1 := by
    rcases h01 with h0 | h1
    · simp [out, h0]
    · simp [out, h1]
  rw [hmod1, hiff x]
  exact hsw.symm

private theorem superexp_not_in_NP (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat)
    (hT : TimeConstructible base T) (hSE : SuperExp T) :
    ¬ (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L) := by
  intro hsub
  rcases hT with ⟨pT, hpT⟩
  let L := fun x => ∃ v, evalM base (4 * pT + 1) x (T x + 2) = some v ∧ v % 2 = 1
  have hL : InDTIME base (fun n => T n + 2) L := diag_in_dtime base hpT
  have hEXP : InEXP base L := inNP_implies_inEXP base L (hsub L hL)
  rcases hEXP with ⟨k, q, hq⟩
  rcases hSE k with ⟨N, hN⟩
  have hle : 2 ^ ((pair q N) ^ k + k) ≤ T (pair q N) := hN (pair q N) (le_pair_right q N)
  exact diag_contradiction base hpT hle hq

/-!
## Part 4: Quadratic Padding Closure of `NP`
-/

private theorem pad_pow_le (x d : Nat) :
    (pair x (x * x)) ^ d + d ≤ x ^ (5 * d + 3 ^ d + d + 2) + (5 * d + 3 ^ d + d + 2) := by
  cases x with
  | zero =>
      have hp : pair 0 (0 * 0) = 0 := rfl
      rw [hp]
      have h0 : 0 ^ d ≤ 1 := by cases d <;> simp
      have h3pos : 1 ≤ 3 ^ d := Nat.pow_pos (by decide)
      have hz : 0 ^ (5 * d + 3 ^ d + d + 2) = 0 := Nat.zero_pow (by omega)
      rw [hz]
      omega
  | succ x' =>
      cases x' with
      | zero =>
          have hp : pair 1 (1 * 1) = 3 := rfl
          simp only [Nat.zero_add, hp, Nat.one_pow]
          omega
      | succ x'' =>
          let n := x'' + 1 + 1
          have hn2 : 2 ≤ n := by dsimp only [n]; omega
          have hlt : n < n * n := by
            have : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega
          have hp : pair n (n * n) = (n * n) * (n * n) + n := by
            unfold pair
            simp only [hlt, ↓reduceIte]
          have hp_le : pair n (n * n) ≤ n ^ 5 := by
            rw [hp]
            have h4 : (n * n) * (n * n) = n ^ 4 := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
            have hn_le : n ≤ n ^ 4 := by
              have : n ^ 1 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
              simpa only [Nat.pow_one] using this
            have h5 : n ^ 4 + n ^ 4 ≤ n ^ 5 := by
              have hm : n ^ 4 * 2 ≤ n ^ 4 * n := Nat.mul_le_mul_left _ hn2
              have hp5 : n ^ 5 = n ^ 4 * n := Nat.pow_succ n 4
              omega
            omega
          have hpd : (pair n (n * n)) ^ d ≤ n ^ (5 * d) := by
            have h1 : (pair n (n * n)) ^ d ≤ (n ^ 5) ^ d := Nat.pow_le_pow_left hp_le d
            rw [← Nat.pow_mul] at h1
            exact h1
          have h3pos : 1 ≤ 3 ^ d := Nat.pow_pos (by decide)
          have h5d : n ^ (5 * d) ≤ n ^ (5 * d + 3 ^ d + d + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          dsimp only [n] at hpd h5d
          omega

private theorem inNP_quad_pad (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop)
    (hNP : InNP base L) : InNP base (fun x => L (pair x (x * x))) := by
  rcases hNP with ⟨pv, kw, kt, htot, hiff⟩
  let pv' := 4 * pair pv kw + 3
  let kw' := 5 * kw + 3 ^ kw + kw + 2
  let kt' := 5 * kt + 3 ^ kt + kt + 3
  have h3kt : 1 ≤ 3 ^ kt := Nat.pow_pos (by decide)
  have hkt_le : ∀ x : Nat, (pair x (x * x)) ^ kt + kt ≤ x ^ kt' + kt' - 1 := by
    intro x
    have h1 := pad_pow_le x kt
    have h2 : x ^ (5 * kt + 3 ^ kt + kt + 2) ≤ x ^ (5 * kt + 3 ^ kt + kt + 3) := by
      cases x with
      | zero =>
          have hz1 : 0 ^ (5 * kt + 3 ^ kt + kt + 2) = 0 := Nat.zero_pow (by omega)
          have hz2 : 0 ^ (5 * kt + 3 ^ kt + kt + 3) = 0 := Nat.zero_pow (by omega)
          rw [hz1, hz2]
          exact Nat.le_refl 0
      | succ x' => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    dsimp only [kt']
    omega
  have hmod : pv' % 4 = 3 := by dsimp only [pv']; omega
  have hdiv : pv' / 4 = pair pv kw := by dsimp only [pv']; omega
  have h0ne : ¬ (3 : Nat) = 0 := by decide
  have h1ne : ¬ (3 : Nat) = 1 := by decide
  have h2ne : ¬ (3 : Nat) = 2 := by decide
  refine ⟨pv', kw', kt', ?_, ?_⟩
  · intro x w _
    have ht_le := hkt_le x
    have hTpos : 1 ≤ x ^ kt' + kt' := by dsimp only [kt']; omega
    have hTeq : x ^ kt' + kt' = (x ^ kt' + kt' - 1) + 1 := by omega
    rw [hTeq, evalM]
    simp only [hmod, hdiv, h0ne, h1ne, h2ne, ↓reduceIte, unpair_pair]
    rcases Decidable.em (w < 2 ^ ((pair x (x * x)) ^ kw + kw)) with hw | hw
    · simp only [hw, ↓reduceIte]
      rcases htot (pair x (x * x)) w hw with ⟨v, hv⟩
      exact ⟨v, evalM_mono base pv (pair (pair x (x * x)) w) ht_le hv⟩
    · simp only [hw, ↓reduceIte]
      exact ⟨0, rfl⟩
  · intro x
    have hw_le : 2 ^ ((pair x (x * x)) ^ kw + kw) ≤ 2 ^ (x ^ kw' + kw') :=
      Nat.pow_le_pow_right (by decide) (pad_pow_le x kw)
    have ht_le := hkt_le x
    have hTpos : 1 ≤ x ^ kt' + kt' := by dsimp only [kt']; omega
    have hTeq : x ^ kt' + kt' = (x ^ kt' + kt' - 1) + 1 := by omega
    dsimp only
    rw [hiff (pair x (x * x))]
    constructor
    · rintro ⟨w, hw, v, hv, hodd⟩
      refine ⟨w, Nat.lt_of_lt_of_le hw hw_le, v, ?_, hodd⟩
      rw [hTeq, evalM]
      simp only [hmod, hdiv, h0ne, h1ne, h2ne, ↓reduceIte, unpair_pair, hw]
      exact evalM_mono base pv (pair (pair x (x * x)) w) ht_le hv
    · rintro ⟨w, _, v, hv, hodd⟩
      rw [hTeq, evalM] at hv
      simp only [hmod, hdiv, h0ne, h1ne, h2ne, ↓reduceIte, unpair_pair] at hv
      rcases Decidable.em (w < 2 ^ ((pair x (x * x)) ^ kw + kw)) with hw | hw
      · simp only [hw, ↓reduceIte] at hv
        rcases htot (pair x (x * x)) w hw with ⟨v₀, hv₀⟩
        have hv₀' : evalM base pv (pair (pair x (x * x)) w) (x ^ kt' + kt' - 1) = some v₀ :=
          evalM_mono base pv (pair (pair x (x * x)) w) ht_le hv₀
        have heq : v = v₀ := Option.some.inj (hv.symm.trans hv₀')
        rw [heq] at hodd
        exact ⟨w, hw, v₀, hv₀, hodd⟩
      · simp only [hw, ↓reduceIte] at hv
        have : v = 0 := Option.some.inj hv.symm
        omega

end OMA.P_mo_224548

theorem OMA.solution : type_of% @OMA.S_mo_224548.main :=
  ⟨⟨OMA.P_mo_224548.unpair_pair,
    fun base p x _ _ _ hle h => OMA.P_mo_224548.evalM_mono base p x hle h⟩,
   ⟨OMA.P_mo_224548.time_hierarchy, OMA.P_mo_224548.superpoly_not_in_P⟩,
   ⟨fun base T hT hSP hsub => by
      rcases OMA.P_mo_224548.superpoly_not_in_P base T hT hSP with ⟨L, hL, hnotP⟩
      exact ⟨L, hsub L hL, hnotP⟩,
    fun base hPeqNP T hT hSP hsub => by
      rcases OMA.P_mo_224548.superpoly_not_in_P base T hT hSP with ⟨L, hL, hnotP⟩
      exact hnotP (hPeqNP L (hsub L hL))⟩,
   ⟨OMA.P_mo_224548.inNP_implies_inEXP, OMA.P_mo_224548.superexp_not_in_NP⟩,
   ⟨fun base T₀ T hNPsub hT hdom hsub => by
      rcases OMA.P_mo_224548.time_hierarchy base T T₀ hT hdom with ⟨L, hL, hnotT₀⟩
      exact hnotT₀ (hNPsub L (hsub L hL)),
    OMA.P_mo_224548.inNP_quad_pad⟩⟩
