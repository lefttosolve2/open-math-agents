import OMAStatements.S_mo_450153
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

open OMA.S_mo_450153

private theorem period_pos (m : ℕ) : 0 < period m := by
  unfold period
  omega

private theorem mod_bounds (x : ℤ) (m : ℕ) : 0 ≤ x % period m ∧ x % period m < period m :=
  ⟨Int.emod_nonneg _ (ne_of_gt (period_pos m)), Int.emod_lt_of_pos _ (period_pos m)⟩

private def ofBlock (m : ℕ) (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x < period m) : Fin (m + 1) :=
  ⟨x.toNat, by unfold period at h₁; omega⟩

private theorem ofBlock_val (m : ℕ) (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x < period m) :
    ((ofBlock m x h₀ h₁).val : ℤ) = x := by
  change (x.toNat : ℤ) = x
  omega

private def residue (m : ℕ) (x : ℤ) : Fin (m + 1) :=
  ofBlock m (x % period m) (mod_bounds x m).1 (mod_bounds x m).2

private theorem residue_val (m : ℕ) (x : ℤ) : ((residue m x).val : ℤ) = x % period m :=
  ofBlock_val _ _ _ _

private theorem fin_bound {m : ℕ} (i : Fin (m + 1)) : (i.val : ℤ) < period m := by
  unfold period
  have := i.isLt
  omega

private theorem lift_block {m n : ℕ} (f : CutHom m n) (i : Fin (m + 1)) :
    0 ≤ f.toFun i.val ∧ f.toFun i.val < period n := by
  have h := f.comm (i.val : ℤ)
  rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (fin_bound i)] at h
  have e := Int.emod_add_mul_ediv (f.toFun i.val) (period n)
  rw [h, mul_zero, add_zero] at e
  rw [← e]
  exact mod_bounds _ _

private def restrict {m n : ℕ} (f : CutHom m n) : Fin (m + 1) →o Fin (n + 1) where
  toFun i := ofBlock n (f.toFun i.val) (lift_block f i).1 (lift_block f i).2
  monotone' := by
    intro i j h
    change (f.toFun i.val).toNat ≤ (f.toFun j.val).toNat
    exact Int.toNat_le_toNat (f.mono (by exact_mod_cast h))

private theorem restrict_val {m n : ℕ} (f : CutHom m n) (i : Fin (m + 1)) :
    ((restrict f i).val : ℤ) = f.toFun i.val :=
  ofBlock_val _ _ (lift_block f i).1 (lift_block f i).2

private theorem extend_exists {m n : ℕ} (g : Fin (m + 1) →o Fin (n + 1)) :
    ∃ f : CutHom m n, restrict f = g := by
  let F (x : ℤ) : ℤ := (g (residue m x)).val + period n * (x / period m)
  have shift (x k : ℤ) : F (x + period m * k) = F x + period n * k := by
    dsimp only [F, residue]
    simp only [Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos m)), mul_add, add_assoc]
  have mono : Monotone F := by
    intro x y hxy
    have hq := Int.ediv_le_ediv (period_pos m) hxy
    by_cases h : x / period m = y / period m
    · have hr : residue m x ≤ residue m y := by
        have hx := Int.emod_add_mul_ediv x (period m)
        have hy := Int.emod_add_mul_ediv y (period m)
        rw [h] at hx
        have hx' := residue_val m x
        have hy' := residue_val m y
        change (residue m x).val ≤ (residue m y).val
        omega
      have hg := g.monotone hr
      dsimp only [F]
      rw [h]
      change (g (residue m x)).val ≤ (g (residue m y)).val at hg
      omega
    · have hq' : x / period m + 1 ≤ y / period m := by omega
      have hmul := mul_le_mul_of_nonneg_left hq' (period_pos n).le
      rw [mul_add, mul_one] at hmul
      have hb := fin_bound (g (residue m x))
      have hby : 0 ≤ ((g (residue m y)).val : ℤ) := Int.natCast_nonneg _
      dsimp only [F]
      omega
  have comm (x : ℤ) : F x / period n = x / period m := by
    dsimp only [F]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos n)),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (fin_bound _), zero_add]
  let f : CutHom m n := ⟨⟨F, mono, shift⟩, comm⟩
  refine ⟨f, ?_⟩
  ext i
  have hi : (i.val : ℤ) / period m = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (fin_bound i)
  have he : residue m i.val = i := by
    have he := residue_val m i.val
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (fin_bound i)] at he
    exact Fin.ext (by exact_mod_cast he)
  have hval := restrict_val f i
  change ((restrict f i).val : ℤ) = F i.val at hval
  dsimp only [F] at hval
  rw [hi, mul_zero, add_zero, he] at hval
  exact_mod_cast hval

private theorem restrict_injective {m n : ℕ} :
    Function.Injective (restrict (m := m) (n := n)) := by
  intro f g h
  have same (x : ℤ) : f.toFun x = g.toFun x := by
    have hx := Int.emod_add_mul_ediv x (period m)
    have hi := residue_val m x
    have he := congrArg (fun v : Fin (m + 1) →o Fin (n + 1) =>
      ((v (residue m x)).val : ℤ)) h
    change ((restrict f (residue m x)).val : ℤ) = ((restrict g (residue m x)).val : ℤ) at he
    rw [restrict_val, restrict_val, hi] at he
    calc
      f.toFun x = f.toFun (x % period m) + period n * (x / period m) := by
        simpa only [hx] using f.shift (x % period m) (x / period m)
      _ = g.toFun x := by
        rw [he, ← g.shift, hx]
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f
      cases g
      congr
      exact funext same

private theorem rotate (m : ℕ) (f : Lift m 0) :
    ∃ r : ℤ, 0 ≤ r ∧ r < period m ∧
      ∀ x : ℤ, f.toFun x = (x + r) / period m + f.toFun 0 := by
  classical
  have hend : f.toFun (period m) = f.toFun 0 + 1 := by
    simpa [period] using f.shift 0 1
  have hex : ∃ k : ℕ, f.toFun 0 < f.toFun k := ⟨m + 1, by
    change f.toFun 0 < f.toFun (period m)
    rw [hend]
    omega⟩
  let k := Nat.find hex
  have hk : f.toFun 0 < f.toFun (k : ℤ) := Nat.find_spec hex
  have hk₀ : 0 < k := by by_contra hn; simp [show k = 0 by omega] at hk
  have hk₁ : k ≤ m + 1 := Nat.find_min' hex (by
    change f.toFun 0 < f.toFun (period m)
    rw [hend]
    omega)
  let r := period m - (k : ℤ)
  have hpr := period_pos m
  have hr₀ : 0 ≤ r := by dsimp [r, period]; omega
  have hr₁ : r < period m := by dsimp [r]; omega
  refine ⟨r, hr₀, hr₁, ?_⟩
  have block (x : ℤ) (hx : 0 ≤ x) (hx' : x < period m) :
      f.toFun x = (x + r) / period m + f.toFun 0 := by
    have hlo := f.mono hx
    have hhi := f.mono hx'.le
    rw [hend] at hhi
    by_cases hkx : x < (k : ℤ)
    · have hf : ¬ f.toFun 0 < f.toFun (x.toNat : ℤ) :=
        Nat.find_min hex (show x.toNat < k by omega)
      have hcast : (x.toNat : ℤ) = x := by omega
      rw [hcast] at hf
      have hd : x + r < period m := by dsimp [r]; omega
      rw [Int.ediv_eq_zero_of_lt (by omega) hd]
      omega
    · have hf := f.mono (show (k : ℤ) ≤ x by omega)
      have h₁ : 1 ≤ (x + r) / period m := by
        apply (Int.le_ediv_iff_mul_le hpr).2
        dsimp [r]
        omega
      have h₂ : (x + r) / period m < 2 := by
        apply (Int.ediv_lt_iff_lt_mul hpr).2
        omega
      omega
  intro x
  let y := x % period m
  let q := x / period m
  have hx : y + period m * q = x := Int.emod_add_mul_ediv _ _
  have hb := block y (mod_bounds x m).1 (mod_bounds x m).2
  have hd := Int.add_mul_ediv_left (y + r) q (ne_of_gt hpr)
  have hxr : x + r = (y + r) + period m * q := by omega
  calc
    f.toFun x = f.toFun y + period 0 * q := by simpa only [hx] using f.shift y q
    _ = (x + r) / period m + f.toFun 0 := by
      rw [hxr, hd, hb]
      simp [period]
      omega


private def floorLift {m n : ℕ} (f : Lift m n) : Lift m 0 where
  toFun x := f.toFun x / period n
  mono := fun _ _ h => Int.ediv_le_ediv (period_pos n) (f.mono h)
  shift x k := by
    rw [f.shift, Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos n))]
    simp [period]

private theorem rotation_injective (m : ℕ) (r s : Rotation m)
    (h : ∀ x : ℤ, (x + r.val) / period m = (x + s.val) / period m) : r = s := by
  have hr := r.property
  have hs := s.property
  apply Subtype.ext
  rcases lt_trichotomy r.val s.val with hlt | heq | hgt
  · have h' := h (period m - s.val)
    rw [sub_add_cancel, Int.ediv_self (ne_of_gt (period_pos m)),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h'
    omega
  · exact heq
  · have h' := h (period m - r.val)
    rw [sub_add_cancel, Int.ediv_self (ne_of_gt (period_pos m)),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h'
    omega

private def encode {m n : ℕ} (p : CutHom m n × Rotation m) : CyclicHom m n :=
  cycle (rotated p.1 p.2)

private theorem encode_bijective (m n : ℕ) : Function.Bijective (@encode m n) := by
  constructor
  · rintro ⟨f, r⟩ ⟨g, s⟩ h
    have he : cycle (rotated f r) = cycle (rotated g s) := h
    obtain ⟨k, hk⟩ := Quotient.exact he
    change ∀ x : ℤ, f.toFun (x + r.val) = g.toFun (x + s.val) + period n * k at hk
    have hq (x : ℤ) : (x + r.val) / period m = (x + s.val) / period m + k := by
      simpa only [f.comm, g.comm, Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos n))]
        using congrArg (fun y : ℤ => y / period n) (hk x)
    have hk₀ : k = 0 := by
      have hz := hq 0
      rw [zero_add, zero_add, Int.ediv_eq_zero_of_lt r.property.1 r.property.2,
        Int.ediv_eq_zero_of_lt s.property.1 s.property.2, zero_add] at hz
      exact hz.symm
    subst k
    have hrs := rotation_injective m r s (fun x => by simpa using hq x)
    subst s
    have hfg (x : ℤ) : f.toFun x = g.toFun x := by
      simpa using hk (x - r.val)
    have hfg' : f = g := by
      apply restrict_injective
      ext i
      exact_mod_cast (restrict_val f i).trans ((hfg i.val).trans (restrict_val g i).symm)
    subst g
    rfl
  · intro a
    induction a using Quotient.inductionOn with
    | _ f =>
      obtain ⟨r, hr, hr', hf⟩ := rotate m (floorLift f)
      let k := f.toFun 0 / period n
      change ∀ x : ℤ, f.toFun x / period n = (x + r) / period m + k at hf
      let h : CutHom m n :=
        { toFun := fun x => f.toFun (x - r) + period n * (-k)
          mono := fun _ _ hxy => Int.add_le_add_right (f.mono (sub_le_sub_right hxy r)) _
          shift := fun x j => by
            rw [show x + period m * j - r = x - r + period m * j by omega, f.shift]
            ac_rfl
          comm := fun x => by
            rw [Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos n)), hf, sub_add_cancel]
            omega }
      refine ⟨(h, ⟨r, hr, hr'⟩), Quotient.sound ?_⟩
      refine ⟨-k, fun x => ?_⟩
      change f.toFun (x + r - r) + period n * (-k) = f.toFun x + period n * (-k)
      rw [add_sub_cancel_right]

private theorem cyclic_id_comp {m n : ℕ} (f : CyclicHom m n) :
    (CyclicHom.id m).comp f = f := by
  induction f using Quotient.inductionOn with
  | _ f =>
    apply Quotient.sound
    exact ⟨0, by simp [Lift.comp, translation]⟩

private theorem cyclic_comp_id {m n : ℕ} (f : CyclicHom m n) :
    f.comp (CyclicHom.id n) = f := by
  induction f using Quotient.inductionOn with
  | _ f =>
    apply Quotient.sound
    exact ⟨0, by simp [Lift.comp, translation]⟩

private theorem cyclic_assoc {l m n p : ℕ}
    (f : CyclicHom l m) (g : CyclicHom m n) (h : CyclicHom n p) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction h using Quotient.inductionOn
  rfl

private theorem translation_comp (m : ℕ) (r s : ℤ) :
    (cycle (translation m r)).comp (cycle (translation m s)) =
      cycle (translation m (r + s)) := by
  apply Quotient.sound
  exact ⟨0, by simp [Lift.comp, translation]⟩

private theorem translation_period (m : ℕ) (r k : ℤ) :
    cycle (translation m (r + period m * k)) = cycle (translation m r) := by
  apply Quotient.sound
  exact ⟨k, by simp [translation, Int.add_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_mo_450153.main := by
  refine ⟨rotate, ⟨(fun m n => Equiv.ofBijective (@restrict m n)
    ⟨restrict_injective, extend_exists⟩), ?_, ?_⟩, ?_,
    (fun _ _ f => ⟨cyclic_id_comp f, cyclic_comp_id f⟩),
    (fun _ _ _ _ => cyclic_assoc), translation_comp, translation_period⟩
  · exact fun _ _ => restrict_val
  · intro l m n f g i
    apply Fin.ext
    have hf := restrict_val f i
    have hg := restrict_val g (restrict f i)
    have hfg := restrict_val (f.comp g) i
    change ((restrict (f.comp g) i).val : ℤ) = g.toFun (f.toFun i.val) at hfg
    rw [hf] at hg
    change (restrict (f.comp g) i).val = (restrict g (restrict f i)).val
    exact_mod_cast hfg.trans hg.symm
  · let E (m n : ℕ) := Equiv.ofBijective (@encode m n) (encode_bijective m n)
    refine ⟨fun m n => (E m n).symm, ?_, ?_⟩
    · intro m n f r
      exact (E m n).symm_apply_apply (f, r)
    · intro l m n f r g s
      let a := (cycle (rotated f r)).comp (cycle (rotated g s))
      let p := (E l n).symm a
      have he : cycle ((rotated f r).comp (rotated g s)) =
          cycle (rotated p.1 p.2) := ((E l n).apply_symm_apply a).symm
      obtain ⟨k, hk⟩ := Quotient.exact he
      change ∀ x : ℤ, g.toFun (f.toFun (x + r.val) + s.val) =
        p.1.toFun (x + p.2.val) + period n * k at hk
      have hk' : g.toFun (f.toFun r.val + s.val) / period n = k := by
        simpa only [zero_add, Int.add_mul_ediv_left _ _ (ne_of_gt (period_pos n)),
          p.1.comm, Int.ediv_eq_zero_of_lt p.2.property.1 p.2.property.2]
          using congrArg (fun y : ℤ => y / period n) (hk 0)
      rwa [← hk'] at hk
