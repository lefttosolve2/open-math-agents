import OMAStatements.S_mo_452473
import Mathlib

open OMA.S_mo_452473

namespace OMA.P_mo_452473

theorem sft (α : Type) [Fintype α] (L : ℕ) (hL : 1 ≤ L)
    (allowed : Set (Fin L → α)) (X : Set (ℤ → α)) (hX : IsSFT1D L allowed X)
    (hn : X.Nonempty) :
    ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
      ∀ n : ℤ, y (n + p) = y n := by
  classical
  obtain ⟨x, hx⟩ := hn
  let N := Fintype.card α ^ (L - 1)
  let f (a : Fin (N + 1)) (i : Fin (L - 1)) := x ((a.val : ℤ) + i.val)
  obtain ⟨a, b, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
  obtain ⟨a, b, hab, he⟩ : ∃ a b : Fin (N + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (fun h => hn (Fin.ext h)) with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  let p := b.val - a.val
  have hp : 0 < p := by omega
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
  let y (n : ℤ) := x (a.val + n % (p : ℤ))
  have hwindow (i : ℕ) (hi : i < L) (n : ℤ) :
      y (n + i) = x (a.val + n % (p : ℤ) + i) := by
    induction i generalizing n with
    | zero => simp [y]
    | succ i ih =>
      rw [show n + (↑(i + 1) : ℤ) = (n + 1) + i by push_cast; ring, ih (by omega)]
      have h₀ := Int.emod_nonneg n (ne_of_gt hpz)
      have h₁ := Int.emod_lt_of_pos n hpz
      by_cases h : n % (p : ℤ) + 1 < p
      · rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) h]
        congr 1
        push_cast
        ring
      · have hh : n % (p : ℤ) + 1 = p := by omega
        rw [← Int.emod_add_emod, hh, Int.emod_self, add_zero,
          show (a.val : ℤ) + n % (p : ℤ) + (↑(i + 1) : ℤ) = b.val + i by
            dsimp [p] at hh
            omega]
        exact congrFun he ⟨i, by omega⟩
  refine ⟨y, ?_, p, hp, ?_, fun n => by simp [y, Int.add_emod_right]⟩
  · rw [IsSFT1D] at hX
    subst X
    intro n
    have hw : (fun i : Fin L => y (n + i.val)) =
        fun i : Fin L => x (((a.val : ℤ) + n % (p : ℤ)) + i.val) :=
      funext fun i => hwindow i.val i.isLt n
    rw [hw]
    exact hx _
  · have := b.isLt
    omega

theorem digits (n : ℕ) : thueMorse (2*n) = thueMorse n ∧
    thueMorse (2*n+1) = !thueMorse n := by
  constructor
  · cases n with
    | zero => rfl
    | succ n =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega, thueMorse, if_pos (by omega)]
      congr 1
      omega
  · rw [thueMorse, if_neg (by omega)]
    congr 2
    omega

theorem digit (n r : ℕ) (hr : r < 2) :
    thueMorse (2*n+r) = if r = 0 then thueMorse n else !thueMorse n := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simpa using (digits n).1
  · simpa using (digits n).2

theorem alternate (b c : Bool) (h : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all

theorem noOverlap (p : ℕ) (hp : 0 < p) (m : ℕ)
    (h : ∀ i ≤ p, thueMorse (m+i) = thueMorse (m+p+i)) : False := by
  induction p using Nat.strong_induction_on generalizing m with
  | h p ih =>
    by_cases he : p % 2 = 0
    · apply ih (p/2) (by omega) (by omega) (m/2)
      intro i hi
      have hh := h (2*i) (by omega)
      rw [show m+2*i = 2*(m/2+i)+m%2 by omega,
        show m+p+2*i = 2*(m/2+p/2+i)+m%2 by omega,
        digit _ _ (by omega), digit _ _ (by omega)] at hh
      split at hh <;> simpa using hh
    · have adj (i : ℕ) (hi : i < p) : thueMorse (m+i) ≠ thueMorse (m+(i+1)) := by
        have ev (k : ℕ) (hk : k % 2 = 0) : thueMorse k ≠ thueMorse (k+1) := by
          obtain ⟨h₀, h₁⟩ := digits (k/2)
          rw [show k = 2*(k/2) by omega] at ⊢
          rw [h₀, h₁]
          cases thueMorse (k/2) <;> decide
        by_cases hk : (m+i)%2 = 0
        · simpa [Nat.add_assoc] using ev (m+i) hk
        · rw [h i (by omega), h (i+1) (by omega)]
          simpa [Nat.add_assoc] using ev (m+p+i) (by omega)
      have alt (i : ℕ) (hi : i ≤ p) :
          thueMorse (m+i) = if i%2 = 0 then thueMorse m else !thueMorse m := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [alternate _ _ (adj i (by omega)), ih (by omega)]
          by_cases hi : i%2 = 0 <;> simp [hi, show ((i+1)%2 = 0) ↔ ¬ i%2 = 0 by omega]
      have hh := h 0 (by omega)
      simp [alt p le_rfl, he] at hh

theorem blocks (s a i : ℕ) (hi : i < 2^s) :
    thueMorse (2^s*a+i) = if thueMorse a then !thueMorse i else thueMorse i := by
  induction s generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    cases ha : thueMorse a <;> simp [ha, thueMorse]
  | succ s ih =>
    have hp : i/2 < 2^s := by rw [pow_succ] at hi; omega
    rw [show 2^(s+1)*a+i = 2*(2^s*a+i/2)+i%2 by rw [pow_succ]; ring_nf; omega,
      digit _ _ (by omega), ih _ hp]
    conv_rhs => rw [show i = 2*(i/2)+i%2 by omega, digit _ _ (by omega)]
    by_cases h : i%2 = 0 <;> cases ha : thueMorse a <;> simp [h, ha]

theorem nonemptyTM : thueMorseSubshift.Nonempty := by
  classical
  let C (j : ℤ × ℕ) : Set (ℤ → Bool) :=
    {x | (fun i : Fin j.2 => x (j.1+i.val)) ∈ Set.range (fun k : ℕ => fun i => thueMorse (k+i.val))}
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty (t := C) (fun j => by
    apply IsClosed.preimage (continuous_pi fun i => continuous_apply (j.1+i.val))
    exact (Set.toFinite _).isClosed) (fun S => by
    have ⟨b, hb⟩ : ∃ b : ℤ, ∀ j ∈ S, 0 ≤ j.1 + b := by
      induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert j S hj ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨max b (-j.1), fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · have := le_max_right b (-k.1)
          omega
        · have := hb k hk
          have := le_max_left b (-j.1)
          omega
    refine ⟨fun n => thueMorse ((n+b).toNat), Set.mem_iInter.mpr fun j =>
      Set.mem_iInter.mpr fun hj => ⟨(j.1+b).toNat, funext fun i => ?_⟩⟩
    have := hb j hj
    exact congrArg thueMorse (by omega))
  exact ⟨x, fun m len => let ⟨k, hk⟩ := Set.mem_iInter.mp hx (m,len); ⟨k, fun i => (congrFun hk i).symm⟩⟩

theorem recurrent (k₀ len : ℕ) : ∃ B : ℕ, ∀ x ∈ thueMorseSubshift, ∀ m : ℤ,
    ∃ j : ℕ, j < B ∧ ∀ i : Fin len, x (m+j+i.val) = thueMorse (k₀+i.val) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, k₀+len < 2^s := ⟨_, Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k₀+len)⟩
  let D := 2^s
  have hD : 0 < D := by positivity
  refine ⟨4*D, fun x hx m => ?_⟩
  obtain ⟨k, hk⟩ := hx m (5*D)
  let a := k/(2*D)+1
  let r := 2*D-k%(2*D)
  have ha : D*(2*a) = k+r := by
    have hm := Nat.div_add_mod k (2*D)
    have hl := Nat.mod_lt k (show 0 < 2*D by omega)
    dsimp [a, r]
    rw [show D*(2*(k/(2*D)+1)) = 2*D*(k/(2*D))+2*D by ring]
    omega
  let e := if thueMorse a then 1 else 0
  have he : e ≤ 1 := by dsimp [e]; split <;> omega
  have hz : thueMorse (2*a+e) = false := by
    rw [digit _ _ (by omega)]
    cases h : thueMorse a <;> simp [e, h]
  have hb : D*e ≤ D := by simpa using Nat.mul_le_mul_left D he
  have hr : r ≤ 2*D := Nat.sub_le ..
  change k₀+len < D at hs
  refine ⟨r+D*e+k₀, by omega, fun i => ?_⟩
  have hi := i.isLt
  have hi' : r+D*e+k₀+i.val < 5*D := by omega
  have hw := hk ⟨r+D*e+k₀+i.val, hi'⟩
  change x (m + (↑(r+D*e+k₀+i.val) : ℤ)) = thueMorse (k+(r+D*e+k₀+i.val)) at hw
  rw [show m+(↑(r+D*e+k₀) : ℤ)+i.val = m+(↑(r+D*e+k₀+i.val) : ℤ) by push_cast; ring, hw,
    show k+(r+D*e+k₀+i.val) = 2^s*(2*a+e)+(k₀+i.val) by
      change _ = D*(2*a+e)+_
      rw [Nat.mul_add, ha]
      omega, blocks s _ _ (by omega), hz]
  rfl

theorem overlapFree (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) : IsOverlapFree x := by
  intro m p hp
  obtain ⟨k, hk⟩ := hx m (2*p+1)
  by_contra! h
  apply noOverlap p hp k
  intro i hi
  have h₀ := hk ⟨i, by omega⟩
  have h₁ := hk ⟨p+i, by omega⟩
  simpa [Nat.cast_add, add_assoc] using h₀.symm.trans ((h i hi).trans (by
    simpa [Nat.cast_add, add_assoc] using h₁))

theorem nonperiodic (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) :
    ¬ IsPeriodic1D x := by
  rintro ⟨p, hp, h⟩
  obtain ⟨i, _, hi⟩ := overlapFree x hx 0 p hp
  exact hi (by simpa [add_comm] using (h i).symm)

theorem noShift (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) (p : ℤ) (hp : p ≠ 0)
    (h : ∀ n, x (n+p) = x n) : False := by
  apply nonperiodic x hx
  refine ⟨p.natAbs, by omega, fun n => ?_⟩
  by_cases hpos : 0 ≤ p
  · convert h n using 2 <;> omega
  · have hh := h (n-p)
    rw [show n-p+p = n by omega] at hh
    convert hh.symm using 2 <;> omega

end OMA.P_mo_452473

open OMA.P_mo_452473

theorem OMA.solution : type_of% @OMA.S_mo_452473.main := by
  refine ⟨sft, ⟨?_, nonemptyTM, ?_, recurrent, fun x hx => ⟨overlapFree x hx, nonperiodic x hx⟩, ?_⟩, ?_, ?_⟩
  · intro n
    simpa [thueMorseSubst] using digits n
  · intro x hx s m len
    obtain ⟨k, hk⟩ := hx (m+s) len
    exact ⟨k, fun i => by simpa [add_right_comm] using hk i⟩
  · intro L hL allowed h
    obtain ⟨y, hy, p, hp, _, hper⟩ := sft Bool L hL allowed _ h nonemptyTM
    exact nonperiodic y hy ⟨p, hp, hper⟩
  · obtain ⟨x, hx⟩ := nonemptyTM
    exact ⟨fun n => (x n.1, x n.2), x, hx, x, hx, fun _ _ => rfl⟩
  · intro x hx p q h
    obtain ⟨u, hu, v, hv, hxy⟩ := hx
    by_contra! hn
    cases h with
    | inl hp =>
      exact noShift u hu p hp fun n => congrArg Prod.fst (by simpa only [hxy] using hn n 0)
    | inr hq =>
      exact noShift v hv q hq fun n => congrArg Prod.snd (by simpa only [hxy] using hn 0 n)
