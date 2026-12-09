import OMAStatements.S_oeis_a278937
import Mathlib

-- Credit: @sunidhiashtekar. Separate roots with a nonbinary decimal digit
-- from roots whose digits are all zero or one, at arbitrary positions.
namespace OMA.R_oeis_a278937_R3

def H1 : Prop := ∀ k : ℕ, k % 10 ≠ 0 → (∃ e : ℕ, 1 < k / 10^e % 10) →
    (∀ d ∈ Nat.digits 10 (k^3), d ≤ 3) → 3 ∈ Nat.digits 10 (k^3) → k = 684917

def H2 : Prop := ∀ k : ℕ, (∀ e : ℕ, k / 10^e % 10 ≤ 1) →
    (∀ d ∈ Nat.digits 10 (k^3), d ≤ 3) → 3 ∈ Nat.digits 10 (k^3) →
    ∃ i j : ℕ, i < j ∧ k = 10^i + 10^j

private theorem shifted {k j d : ℕ} (hk : 0 < k) (hd : d ≠ 0) :
    d ∈ Nat.digits 10 ((k*10^j)^3) ↔ d ∈ Nat.digits 10 (k^3) := by
  rw [show (k*10^j)^3 = 10^(j*3)*k^3 by rw [pow_mul]; ring,
    Nat.digits_base_pow_mul (by decide) (by positivity)]
  simp [hd]

private theorem block_mem {u v s d : ℕ} (hv : 0<v) (hu : u<10^s) (hd : d≠0) :
    d ∈ Nat.digits 10 (u+10^s*v) ↔ d ∈ Nat.digits 10 u ∨ d ∈ Nat.digits 10 v := by
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) u).2 hu
  have ee : (Nat.digits 10 u).length+(s-(Nat.digits 10 u).length)=s := by omega
  have split := Nat.digits_append_zeroes_append_digits (k:=s-(Nat.digits 10 u).length) (n:=u)
    (by decide : 1 < 10) hv
  rw [ee] at split
  rw [← split]
  simp [hd]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278937.main := by
  intro mixed binary k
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
      · by_cases hs : ∀ e : ℕ, k / 10^e % 10 ≤ 1
        · exact Or.inl (binary k hs low mem)
        · push Not at hs
          exact Or.inr ⟨0,by simpa using mixed k ht hs low mem⟩
  · rintro (⟨i,j,hij,eq⟩ | ⟨j,eq⟩)
    · let e := j-i
      have he : 1 ≤ e := by dsimp [e]; omega
      have size : 10 ≤ (10:ℕ)^e := by simpa using (Nat.pow_le_pow_right (n:=10) (by decide) he)
      have root : k=(1+10^e*1)*10^i := by rw [eq,show j=e+i by dsimp [e]; omega,pow_add]; ring
      have hm (d : ℕ) (hd : d ≠ 0) : d ∈ Nat.digits 10 (k^3) ↔ d=1 ∨ d=3 := by
        rw [root,shifted (by positivity) hd,
          show (1+10^e*1)^3 = 1+10^e*(3+10^e*(3+10^e*1)) by ring,
          block_mem (by positivity) (by omega) hd, block_mem (by positivity) (by omega) hd,
          block_mem (by positivity) (by omega) hd]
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

end OMA.R_oeis_a278937_R3
