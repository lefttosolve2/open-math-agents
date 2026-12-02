import OMAStatements.S_mo_429432

namespace OMA.X_mo_429432

open OMA.S_mo_429432 Filter
open scoped Topology

private theorem digit_step (a b : ℕ) (hb : 0 < b) :
    digitSum a b = a/b + digitSum b (a%b) := by
  rw [digitSum, dif_neg hb.ne']

private theorem digit_zero (a : ℕ) : digitSum a 0 = 0 := by
  rw [digitSum, dif_pos rfl]

private theorem digit_lb (a b : ℕ) (hb : 0 < b) : a/b ≤ digitSum a b := by
  rw [digit_step _ _ hb]
  omega

private theorem digit_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < digitSum a b := by
  by_cases h : b ≤ a
  · exact (Nat.div_pos h hb).trans_le (digit_lb _ _ hb)
  · have hlt : a < b := by omega
    rw [digit_step _ _ hb, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, zero_add]
    exact (Nat.div_pos hlt.le ha).trans_le (digit_lb _ _ ha)

private theorem gap_bound {a b : ℕ} (hb : 0 < b) (hq : 2 ≤ a/b) :
    b < (b-a%b) * digitSum a b := by
  let r := a%b
  let d := b-r
  have hrb : r < b := Nat.mod_lt _ hb
  have hd : 0 < d := by omega
  change b < d * digitSum a b
  by_cases hr : r=0
  · have h := Nat.mul_le_mul_left b (hq.trans (digit_lb a b hb))
    simp only [d, hr, Nat.sub_zero]
    omega
  have hrpos : 0 < r := by omega
  have hs : digitSum a b = a/b + digitSum b r := digit_step a b hb
  by_cases hsmall : 2*r ≤ b
  · have hl : 3 ≤ digitSum a b := by
      have hh := (Nat.div_pos hrb.le hrpos).trans_le (digit_lb b r hrpos)
      omega
    have hh := Nat.mul_le_mul_left d hl
    omega
  · have hdiv : b/r=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : b%r=d := by
      rw [Nat.mod_eq_sub_mod hrb.le, Nat.mod_eq_of_lt (by omega : b-r<r)]
    have hTail := digit_step b r hrpos
    rw [hdiv,hmod] at hTail
    have hlow := digit_lb r d hd
    have hrd : r < d*(r/d+1) := by
      have h := Nat.div_add_mod r d
      have hm := Nat.mod_lt r hd
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hbound : r/d+2 ≤ digitSum a b := by omega
    calc
      b = d+r := by omega
      _ < d+d*(r/d+1) := Nat.add_lt_add_left hrd _
      _ = d*(r/d+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbound

private theorem next_lt {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 3 ≤ K)
    (hx : (a : ℝ)/b < K) :
    (a : ℝ)/b + 1/(digitSum a b : ℝ) < K := by
  let q := a/b
  let r := a%b
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hDS : 0 < (digitSum a b : ℝ) := by exact_mod_cast digit_pos ha hb
  have hr : r < b := Nat.mod_lt _ hb
  have hdiv : (a : ℝ)/b = (q : ℝ) + (r : ℝ)/b := by
    have h : (b : ℝ)*(q : ℝ)+(r : ℝ)=a := by exact_mod_cast Nat.div_add_mod a b
    field_simp
    linarith only [h]
  have hq : q < K := by
    have he : (q : ℝ) < K := by
      have hrnon : 0 ≤ (r : ℝ)/b := by positivity
      linarith only [hx,hdiv,hrnon]
    exact_mod_cast he
  by_cases hqK : q+1=K
  · have hs := gap_bound (a := a) hb (by omega : 2 ≤ q)
    have hh : 1/(digitSum a b : ℝ) < ((b-r : ℕ) : ℝ)/b := by
      apply (div_lt_div_iff₀ hDS hbR).2
      rw [one_mul]
      exact_mod_cast hs
    rw [Nat.cast_sub hr.le, sub_div, div_self hbR.ne'] at hh
    rw [hdiv, ← hqK, Nat.cast_add, Nat.cast_one]
    linarith only [hh]
  · have hr1 : (r : ℝ)/b < 1 := (div_lt_one hbR).2 (by exact_mod_cast hr)
    have hs1 : 1/(digitSum a b : ℝ) ≤ 1 :=
      (div_le_one hDS).2 (by exact_mod_cast (show 1 ≤ digitSum a b from digit_pos ha hb))
    have hbound : (q : ℝ)+2 ≤ K := by exact_mod_cast (show q+2 ≤ K by omega)
    rw [hdiv]
    linarith only [hr1,hs1,hbound]

private theorem near_integer_digits (k t : ℕ) (ht : 2 ≤ t) :
    digitSum ((k-1)*t+(t-1)) t = (k-1)+t := by
  let a := (k-1)*t+(t-1)
  have hd : a/t=k-1 := by
    apply Nat.div_eq_of_lt_le
    · dsimp [a]
      omega
    · dsimp [a]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hm : a%t=t-1 := by
    have hh : t*(a/t)+a%t=a := Nat.div_add_mod a t
    rw [hd, mul_comm t] at hh
    change (k-1)*t+a%t = (k-1)*t+(t-1) at hh
    omega
  change digitSum a t = _
  rw [digit_step _ _ (by omega : 0<t),hd,hm]
  congr 1
  by_cases h : t=2
  · subst t
    rw [digit_step 2 1 (by decide)]
    norm_num [digit_zero]
  · have hdiv : t/(t-1)=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : t%(t-1)=1 := by
      rw [Nat.mod_eq_sub_mod (by omega : t-1≤t), show t-(t-1)=1 by omega,
        Nat.mod_eq_of_lt (by omega : 1<t-1)]
    rw [digit_step _ _ (by omega : 0<t-1),hdiv,hmod, digit_step _ _ (by decide : 0<1)]
    simp only [Nat.div_one, Nat.mod_one, digit_zero, add_zero]
    omega

private def sizes : ℕ → ℕ
  | 0 => 2
  | n+1 => sizes n*(sizes n+1)

private theorem sizes_large (n : ℕ) : n+2 ≤ sizes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sizes, Nat.mul_add, Nat.mul_one]
    have hs : 0 < sizes n * sizes n :=
      Nat.mul_pos (by omega : 0<sizes n) (by omega : 0<sizes n)
    omega

theorem result : type_of% @OMA.S_mo_429432.main := by
  constructor
  · intro x h
    obtain ⟨K,hK⟩ := exists_nat_gt (max (3 : ℝ) (x 0))
    have hK₃ : 3 ≤ K := by exact_mod_cast ((le_max_left (3:ℝ) (x 0)).trans hK.le)
    have hxlt (n : ℕ) : x n < K := by
      induction n with
      | zero => exact (le_max_right _ _).trans_lt hK
      | succ n ih =>
        obtain ⟨a,b,ha,hb,he,hn⟩ := h n
        rw [hn,he]
        exact next_lt ha hb hK₃ (he ▸ ih)
    have hmono : Monotone x := monotone_nat_of_le_succ fun n => by
      obtain ⟨a,b,ha,hb,he,hn⟩ := h n
      rw [hn]
      exact le_add_of_nonneg_right (by positivity)
    exact ⟨_, tendsto_atTop_ciSup hmono ⟨(K : ℝ), by rintro _ ⟨n,rfl⟩; exact (hxlt n).le⟩⟩
  · intro k hk
    let t (n : ℕ) : ℕ := (k-1)*sizes n
    let x (n : ℕ) : ℝ := (k : ℝ)-1/(t n : ℝ)
    have hle (n : ℕ) : sizes n ≤ t n := by
      dsimp only [t]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have ht (n : ℕ) : 2 ≤ t n := by have := sizes_large n; have := hle n; omega
    refine ⟨x,?_,?_⟩
    · intro n
      let a := (k-1)*(t n)+(t n-1)
      have ht' := ht n
      have hpos : 0 < t n := by omega
      have hs : (digitSum a (t n) : ℝ) = ((k : ℝ)-1)*((sizes n : ℝ)+1) := by
        rw [near_integer_digits k (t n) ht']
        push_cast [t, show 1 ≤ k by omega]
        ring
      have hT (j : ℕ) : (t j : ℝ) = ((k : ℝ)-1)*(sizes j : ℝ) := by
        simp [t, Nat.cast_sub (show 1 ≤ k by omega)]
      have hnext : (t (n+1) : ℝ) = (t n : ℝ)*((sizes n : ℝ)+1) := by
        rw [hT,hT,sizes]
        push_cast
        ring
      refine ⟨a,t n,by dsimp [a]; omega,hpos,?_,?_⟩
      · dsimp only [x,a]
        push_cast [show 1 ≤ k by omega, show 1 ≤ t n by omega]
        have hh : (t n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
        ring
      · dsimp only [x]
        rw [hnext,hs,hT n]
        have hkk : 0 < (k : ℝ)-1 := by
          have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hbb : 0 < (sizes n : ℝ) := by exact_mod_cast (show 0 < sizes n by have := sizes_large n; omega)
        field_simp
        ring
    · have htop : Tendsto t atTop atTop := tendsto_atTop.2 fun b => by
        filter_upwards [eventually_ge_atTop b] with n hn
        exact hn.trans ((show n ≤ sizes n by have := sizes_large n; omega).trans (hle n))
      have hreal : Tendsto (fun n => (t n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp htop
      simpa [x, one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hreal)

end OMA.X_mo_429432

theorem OMA.solution : type_of% @OMA.S_mo_429432.main := OMA.X_mo_429432.result
