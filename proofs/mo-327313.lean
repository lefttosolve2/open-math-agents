import OMAStatements.S_mo_327313

open OMA.S_mo_327313

namespace OMA.P_mo_327313

def slotCode {g : ℕ} (s : Fin (2 * g - 2) × Fin 3) : ℕ :=
  3 * s.1.val + s.2.val

def slotOf {g : ℕ} (n : ℕ) (hn : n < 3 * (2 * g - 2)) :
    Fin (2 * g - 2) × Fin 3 :=
  (⟨n / 3, by omega⟩, ⟨n % 3, by omega⟩)

theorem code_slot {g n : ℕ} (hn : n < 3 * (2 * g - 2)) :
    slotCode (slotOf n hn) = n := by
  change 3 * (n / 3) + n % 3 = n
  omega

theorem slot_code {g : ℕ} (s : Fin (2 * g - 2) × Fin 3)
    (hs : slotCode s < 3 * (2 * g - 2)) : slotOf (slotCode s) hs = s := by
  apply Prod.ext <;> apply Fin.ext
  · have hi := s.2.isLt
    change (3 * s.1.val + s.2.val) / 3 = s.1.val
    omega
  · have hi := s.2.isLt
    change (3 * s.1.val + s.2.val) % 3 = s.2.val
    omega

def paired {g : ℕ} (hg : 2 ≤ g) : PantsDecomp g where
  cuff p i := ⟨slotCode (p, i) / 2, by
    have hp := p.isLt
    have hi := i.isLt
    change (3 * p.val + i.val) / 2 < 3 * g - 3
    omega⟩
  adj k := (slotOf (2 * k.val) (by have := k.isLt; omega),
    slotOf (2 * k.val + 1) (by have := k.isLt; omega))
  adj_ne k h := by
    have hc := congrArg (slotCode (g := g)) h
    simp only [code_slot] at hc
    omega
  adj_cuff_fst k := by
    apply Fin.ext
    change slotCode (slotOf (2 * k.val) (by have := k.isLt; omega)) / 2 = k.val
    rw [code_slot]
    omega
  adj_cuff_snd k := by
    apply Fin.ext
    change slotCode (slotOf (2 * k.val + 1) (by have := k.isLt; omega)) / 2 = k.val
    rw [code_slot]
    omega
  cuff_mem_adj p i := by
    have hs : slotCode (p, i) < 3 * (2 * g - 2) := by
      have hp := p.isLt
      have hi := i.isLt
      change 3 * p.val + i.val < 3 * (2 * g - 2)
      omega
    by_cases h : slotCode (p, i) % 2 = 0
    · left
      change (p, i) = slotOf (2 * (slotCode (p, i) / 2)) (by omega)
      exact (slot_code (p, i) hs).symm.trans (by congr 1 <;> omega)
    · right
      change (p, i) = slotOf (2 * (slotCode (p, i) / 2) + 1) (by omega)
      exact (slot_code (p, i) hs).symm.trans (by congr 1 <;> omega)

variable {g : ℕ} {P : PantsDecomp g}

theorem test {d : ℕ} (hd : d < 3) (x : DTCurve P) (k : Fin (3 * g - 3)) :
    dtIntersect P x ⟨3 * k.val + d, by have := k.isLt; omega⟩ =
      (match d with
      | 0 => x.m k
      | 1 => dualCoeff P k * (x.t k).natAbs + returnOffset P x.m k
      | _ => dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k) := by
  have hr : (3 * k.val + d) % 3 = d := by omega
  have hk : (⟨(3 * k.val + d) / 3, by have := k.isLt; omega⟩ :
      Fin (3 * g - 3)) = k := Fin.ext (by dsimp; omega)
  simp only [dtIntersect, hr, hk]
  rfl

theorem decode (m : ℕ) (a b : ℤ) (ha : m = 0 → 0 ≤ a) (hb : m = 0 → 0 ≤ b)
    (h₀ : a.natAbs = b.natAbs)
    (h₁ : (a - (m : ℤ)).natAbs = (b - (m : ℤ)).natAbs) : a = b := by
  rcases Int.natAbs_eq_natAbs_iff.mp h₀ with h | h
  · exact h
  · rcases Int.natAbs_eq_natAbs_iff.mp h₁ with h' | h'
    · omega
    · have hm : m = 0 := by omega
      have := ha hm
      have := hb hm
      omega

theorem cancelDual (k : Fin (3 * g - 3)) (a b r : ℕ)
    (h : dualCoeff P k * a + r = dualCoeff P k * b + r) : a = b := by
  have hp : 0 < dualCoeff P k := by unfold dualCoeff; split <;> decide
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h)

def signed (a : ℤ) : DTCurve P where
  m := fun _ => 2
  t := fun _ => a
  twist_nonneg := fun _ h => by cases h
  pants_even := fun _ => ⟨3, rfl⟩

theorem signed_ne (hg : 2 ≤ g) : (signed 1 : DTCurve P) ≠ signed (-1) := by
  intro h
  have hc := congrArg (fun x : DTCurve P => x.t ⟨0, by omega⟩) h
  change (1 : ℤ) = -1 at hc
  omega

end OMA.P_mo_327313

open OMA.P_mo_327313

theorem OMA.solution : type_of% @OMA.S_mo_327313.main := by
  refine ⟨fun _ hg => ⟨paired hg⟩, ?_, ?_, ?_⟩
  · intro g hg P x y h
    have atIdx (k : Fin (3 * g - 3)) (d : ℕ) (hd : d < 3) :=
      congrFun h (⟨3 * k.val + d, by have := k.isLt; omega⟩ : Fin (9 * g - 9))
    have hm : x.m = y.m := funext fun k => by
      simpa only [test (by decide : 0 < 3)] using atIdx k 0 (by decide)
    have ht : x.t = y.t := funext fun k => by
      have h₀ := atIdx k 1 (by decide)
      have h₁ := atIdx k 2 (by decide)
      simp only [test (by decide : 1 < 3), hm] at h₀
      simp only [test (by decide : 2 < 3), hm] at h₁
      exact decode (y.m k) (x.t k) (y.t k) (hm ▸ x.twist_nonneg k)
        (y.twist_nonneg k) (cancelDual k _ _ _ h₀) (cancelDual k _ _ _ h₁)
    cases x
    cases y
    cases hm
    cases ht
    rfl
  · intro g hg P x k
    constructor
    · rw [test (by decide : 2 < 3), test (by decide : 1 < 3)]
      simp [dehnTwistInv]
    · intro j
      simpa only [Nat.add_zero] using
        (test (by decide : 0 < 3) (dehnTwist P k x) j).trans
          (test (by decide : 0 < 3) x j).symm
  · intro g hg P
    constructor
    · intro h
      apply signed_ne (P := P) hg
      apply h
      funext k
      simpa only [Nat.add_zero] using
        (test (by decide : 0 < 3) (signed (P := P) 1) k).trans
          (test (by decide : 0 < 3) (signed (P := P) (-1)) k).symm
    · intro h
      apply signed_ne (P := P) hg
      apply h
      funext idx
      let k : Fin (3 * g - 3) := ⟨idx.val / 2, by have := idx.isLt; omega⟩
      have hd : idx.val % 2 < 3 := by omega
      change dtIntersect P (signed 1) ⟨3 * k.val + idx.val % 2, _⟩ =
        dtIntersect P (signed (-1)) ⟨3 * k.val + idx.val % 2, _⟩
      simp only [test hd]
      have hr : idx.val % 2 = 0 ∨ idx.val % 2 = 1 := by omega
      rcases hr with hr | hr <;> simp [hr, signed]
