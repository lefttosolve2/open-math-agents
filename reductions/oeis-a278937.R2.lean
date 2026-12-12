import OMAStatements.S_oeis_a278937
import Mathlib

namespace OMA.R_oeis_a278937_R2

-- Credit: @sunidhiashtekar. Shorten a gap whose two sides generate four
-- separate blocks in the cube. One need only classify irreducible roots.
def H1 : Prop := ∀ k : ℕ, k % 10 ≠ 0 →
    (¬ ∃ a b s : ℕ, 0 < a ∧ 0 < b ∧ 684917 < b + 10^s*a ∧
      b^3 < 10^s ∧ 3*a*b^2 < 10^s ∧ 3*a^2*b < 10^s ∧
      k = b + 10^(s+1)*a) →
    (∀ d ∈ Nat.digits 10 (k^3), d ≤ 3) → 3 ∈ Nat.digits 10 (k^3) →
    (∃ i j : ℕ, i < j ∧ k = 10^i + 10^j) ∨ k = 684917

/-- The multiset of positions may change, but membership of each nonzero
digit is read from the four ordinary integer coefficients. -/
def H2 : Prop := ∀ a b s : ℕ, 0 < a → 0 < b →
    b^3 < 10^s → 3*a*b^2 < 10^s → 3*a^2*b < 10^s →
    ∀ d : ℕ, d ≠ 0 → (d ∈ Nat.digits 10 ((b+10^s*a)^3) ↔
      d ∈ Nat.digits 10 (b^3) ∨ d ∈ Nat.digits 10 (3*a*b^2) ∨
      d ∈ Nat.digits 10 (3*a^2*b) ∨ d ∈ Nat.digits 10 (a^3))

private theorem shifted {k j d : ℕ} (hk : 0 < k) (hd : d ≠ 0) :
    d ∈ Nat.digits 10 ((k*10^j)^3) ↔ d ∈ Nat.digits 10 (k^3) := by
  rw [show (k*10^j)^3 = 10^(j*3)*k^3 by rw [pow_mul]; ring,
    Nat.digits_base_pow_mul (by decide) (by positivity)]
  simp [hd]

private theorem lift_pair {a b s i j : ℕ} (ha : 0<a) (hb : 0<b)
    (small : b < 10^s) (hij : i<j) (eq : b + 10^s*a = 10^i+10^j) :
    b + 10^(s+1)*a = 10^i + 10^(j+1) := by
  have hi : i<s := by
    by_contra! h
    have di : 10^s ∣ (10:ℕ)^i := pow_dvd_pow 10 h
    have dj : 10^s ∣ (10:ℕ)^j := pow_dvd_pow 10 (by omega)
    have dd := dvd_add di dj
    rw [← eq, Nat.dvd_add_left (dvd_mul_right _ _)] at dd
    exact (Nat.not_le_of_gt small) (Nat.le_of_dvd hb dd)
  have hj : s≤j := by
    by_contra! h
    have hj' : 10^(j+1) ≤ (10:ℕ)^s := Nat.pow_le_pow_right (by decide) h
    have hi' : (10:ℕ)^i ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
    have prod : 10^s ≤ 10^s*a := Nat.le_mul_of_pos_right _ ha
    rw [pow_succ] at hj'
    omega
  have ei : (10:ℕ)^i < 10^s := Nat.pow_lt_pow_right (by decide) hi
  obtain ⟨w,hw⟩ := pow_dvd_pow (10:ℕ) hj
  rw [hw] at eq
  have bm := congrArg (fun z : ℕ => z % 10^s) eq
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt ei] at bm
  rw [bm] at eq ⊢
  have ha' : a=w := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(10:ℕ)^s) (by omega)
  rw [ha',pow_succ,pow_succ,hw]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278937.main := by
  intro core blocks k
  constructor
  · induction k using Nat.strong_induction_on with
    | h k ih =>
      rintro ⟨low,⟨_,mem,rfl⟩⟩
      have hk : 0 < k := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at mem
      by_cases ht : k % 10 = 0
      · obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero ht
        have hmpos : 0 < m := by omega
        have eq : k=m*10^1 := by omega
        have prev := ih m (by omega) ⟨fun d hd => by
          by_cases hz : d=0
          · omega
          · apply low d; rw [eq]; exact (shifted hmpos hz).2 hd,
          3,(shifted hmpos (by decide : 3≠0)).1 (eq ▸ mem),rfl⟩
        rcases prev with ⟨i,j,hij,hm'⟩ | ⟨j,hm'⟩
        · exact Or.inl ⟨i+1,j+1,by omega,by rw [eq,hm',pow_succ 10 i,pow_succ 10 j]; ring⟩
        · exact Or.inr ⟨j+1,by rw [eq,hm',pow_succ 10 j]; ring⟩
      · by_cases cut : ∃ a b s : ℕ, 0 < a ∧ 0 < b ∧ 684917 < b + 10^s*a ∧
              b^3 < 10^s ∧ 3*a*b^2 < 10^s ∧ 3*a^2*b < 10^s ∧ k=b+10^(s+1)*a
        · obtain ⟨a,b,s,ha,hb,hex,hu,hv,hw,eq⟩ := cut
          have step : (10:ℕ)^s < 10^(s+1) := Nat.pow_lt_pow_right (by decide) (by omega)
          have lt : b+10^s*a < k := by rw [eq]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right step ha) _
          have same (d : ℕ) (hd : d ≠ 0) : d ∈ Nat.digits 10 (k^3) ↔ d ∈ Nat.digits 10 ((b+10^s*a)^3) := by
            rw [eq,blocks a b (s+1) ha hb (by omega) (by omega) (by omega) d hd,
              blocks a b s ha hb hu hv hw d hd]
          have prev := ih _ lt ⟨fun d hd => by
            by_cases hz : d=0
            · omega
            · exact low d ((same d hz).2 hd),3,(same 3 (by decide)).1 mem,rfl⟩
          rcases prev with ⟨i,j,hij,ef⟩ | ⟨j,ef⟩
          · exact Or.inl ⟨i,j+1,by omega,eq.trans (lift_pair ha hb (by nlinarith [Nat.one_le_pow 3 b (by omega)]) hij ef)⟩
          · cases j with
            | zero => simp at ef; omega
            | succ j =>
              have hs : 0 < s := by
                by_contra! hz
                rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hu
                have hpb : 0 < b^3 := pow_pos hb _
                omega
              have dvd₁ : 10 ∣ (10:ℕ)^s := dvd_pow_self 10 (by omega)
              have dvd₂ : 10 ∣ (10:ℕ)^(s+1) := dvd_pow_self 10 (by omega)
              have db : 10 ∣ b := by
                apply (Nat.dvd_add_left (dvd_mul_of_dvd_left dvd₁ a)).mp
                rw [ef,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 10 _) _
              exact False.elim (ht (Nat.mod_eq_zero_of_dvd (eq ▸ dvd_add db (dvd_mul_of_dvd_left dvd₂ a))))
        · rcases core k ht cut low mem with h | h
          · exact Or.inl h
          · exact Or.inr ⟨0,by simpa using h⟩
  · rintro (⟨i,j,hij,eq⟩ | ⟨j,eq⟩)
    · let e := j-i
      have he : 1 ≤ e := by dsimp [e]; omega
      have size : 10 ≤ (10:ℕ)^e := by simpa using (Nat.pow_le_pow_right (n:=10) (by decide) he)
      have root : k=(1+10^e*1)*10^i := by rw [eq,show j=e+i by dsimp [e]; omega,pow_add]; ring
      have hm (d : ℕ) (hd : d ≠ 0) : d ∈ Nat.digits 10 (k^3) ↔ d=1 ∨ d=3 := by
        rw [root,shifted (by positivity) hd,blocks 1 1 e (by decide) (by decide) (by simp;omega) (by simp;omega) (by simp;omega) d hd]
        norm_num [Nat.digits_of_lt]
        tauto
      exact ⟨fun d h => by by_cases hz : d=0; omega; rcases (hm d hz).1 h with rfl|rfl <;> decide,
        3,(hm 3 (by decide)).2 (Or.inr rfl),rfl⟩
    · have same (d : ℕ) (hd : d≠0) := shifted (j:=j) (k:=684917) (by decide) hd
      rw [eq]
      have cube : Nat.digits 10 (684917^3) = [3,1,2,3,2,3,1,3,1,2,0,3,2,0,3,1,2,3] := by decide +kernel
      refine ⟨fun d h => ?_,3,(same 3 (by decide)).2 (by rw [cube]; decide),rfl⟩
      by_cases hz : d=0
      · omega
      · have hd := (same d hz).1 h
        rw [cube] at hd
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
        omega

end OMA.R_oeis_a278937_R2
