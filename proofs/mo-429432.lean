import OMAStatements.S_mo_429432

/-! Proof of the finite-limit and integer-image assertions for Bacher’s question. -/
namespace OMA.S_mo_429432
open Filter

lemma digitSum_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < digitSum a b := by
  rw [digitSum, dif_neg (by omega : b ≠ 0)]
  by_cases h : b ≤ a
  · have := Nat.div_pos h hb
    omega
  · have hab : a < b := by omega
    rw [Nat.mod_eq_of_lt hab, Nat.div_eq_of_lt hab, digitSum, dif_neg (by omega : a ≠ 0)]
    have := Nat.div_pos hab.le ha
    omega

lemma digitSum_barrier (a b K : ℕ) (hb : 0 < b) (ha : 0 < a)
    (hK : 3 ≤ K) (hab : a < K * b) :
    a * digitSum a b + b < K * (b * digitSum a b) := by
  let S := digitSum a b
  change a*S+b<K*(b*S)
  have hS : 1 ≤ S := digitSum_pos a b ha hb
  let d := K*b-a
  have hd1 : 0 < d := Nat.sub_pos_of_lt hab
  have had : a+d=K*b := Nat.add_sub_of_le hab.le
  suffices hz : b < d*S by nlinarith only [hz, congrArg (· * S) had]
  by_cases hbig : b < d
  · exact lt_of_lt_of_le hbig (Nat.le_mul_of_pos_right _ hS)
  have hdb : d ≤ b := le_of_not_gt hbig
  let r := b-d
  have hr : r < b := by dsimp [r]; omega
  have hrd : r+d=b := Nat.sub_add_cancel hdb
  have haq : a = r + b*(K-1) := by
    have h1 : K-1+1=K := by omega
    nlinarith only [had, hrd, congrArg (b * ·) h1]
  have he : S = (K-1) + digitSum b r := by
    unfold S
    rw [digitSum, dif_neg (by omega : b ≠ 0), haq, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.zero_add]
  by_cases hzero : r=0
  · have hs : 2 ≤ S := by omega
    have hz := Nat.mul_le_mul_left d hs
    nlinarith only [hrd,hzero,hd1,hz]
  have hrp : 0 < r := by omega
  have hbs : 1 ≤ digitSum b r := digitSum_pos _ _ hb hrp
  by_cases hhalf : r ≤ d
  · have hs : 3 ≤ S := by omega
    have hz := Nat.mul_le_mul_left d hs
    nlinarith only [hhalf,hrd,hz,hd1]
  have hbr : b=r+d := hrd.symm
  have hrem : b%r=d := by rw [hbr,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have he2 : digitSum b r = b/r+digitSum r d := by rw [digitSum,dif_neg hzero,hrem]
  have he3 : digitSum r d = r/d+digitSum d (r%d) := by rw [digitSum,dif_neg (by omega : d ≠ 0)]
  have hposbr : 0 < b/r := Nat.div_pos hr.le hrp
  have hq : r/d+2 ≤ S := by omega
  have hz := Nat.mul_le_mul_left d hq
  have hm := Nat.mod_add_div r d
  have hmd := Nat.mod_lt r hd1
  nlinarith only [hz,hm,hmd,hrd]

lemma step_lt (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 3 ≤ K)
    (hab : a < K * b) :
    (a : ℝ) / b + 1 / (digitSum a b : ℝ) < K := by
  have hS : 0 < digitSum a b := digitSum_pos a b ha hb
  have hh := digitSum_barrier a b K hb ha hK hab
  have hh' : (a : ℝ) * digitSum a b + b < K * (b * digitSum a b) := by exact_mod_cast hh
  rw [div_add_div _ _ (by positivity : (b:ℝ) ≠ 0) (by positivity : (digitSum a b:ℝ) ≠ 0), div_lt_iff₀ (by positivity)]
  simpa using hh'

 theorem finiteLimit : ∀ x : ℕ → ℝ, IsOrbit x → ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l) := by
  intro x hx
  obtain ⟨a,b,ha,hb,hx0,hn⟩ := hx 0
  let K : ℕ := a + 2
  have hK : 3 ≤ K := by dsimp [K]; omega
  have h0 : x 0 < (K : ℝ) := by
    rw [hx0]
    dsimp [K]
    have hbR : (0:ℝ) < b := by positivity
    apply (div_lt_iff₀ hbR).2
    push_cast
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith [mul_nonneg (by positivity : 0 ≤ (a:ℝ)) (sub_nonneg.mpr h1)]
  have hbound : ∀ n, x n < (K : ℝ) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨c,d,hc,hd,hcn,hnn⟩ := hx n
      have hcd : c < K*d := by
        by_contra hh
        have hh' : K*d ≤ c := Nat.le_of_not_gt hh
        have hreal : (K : ℝ) ≤ (c : ℝ) / d := by
          apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).2
          exact_mod_cast hh'
        linarith [ih, hcn]
      rw [hnn, hcn]
      exact step_lt c d K hc hd hK hcd
  have hmono : Monotone x := by
    apply monotone_nat_of_le_succ
    intro m
    obtain ⟨c,d,hc,hd,hcn,hnn⟩ := hx m
    have hS : 0 < digitSum c d := digitSum_pos c d hc hd
    have hinc : 0 ≤ (1 / (digitSum c d : ℝ)) := by positivity
    have hs : x m ≤ x (m+1) := by rw [hnn]; linarith
    exact hs
  have hbounded : BddAbove (Set.range x) := by
    refine ⟨(K : ℝ), ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hbound n).le
  exact ⟨_, tendsto_atTop_ciSup hmono hbounded⟩

private lemma digitSum_special (d h : ℕ) (hd : 3 ≤ d) :
    digitSum (d-1+d*h) d = h+d := by
  have hr : d-1 < d := by omega
  have h1 : 1 < d-1 := by omega
  have hd' : d = 1+(d-1)*1 := by omega
  have hq : d/(d-1)=1 := by
    conv_lhs => lhs; rw [hd']
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1]
  have hm : d%(d-1)=1 := by
    conv_lhs => lhs; rw [hd']
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  rw [digitSum, dif_neg (by omega : d ≠ 0), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, digitSum, dif_neg (by omega : d-1 ≠ 0), hq, hm,
    digitSum, dif_neg (by decide : (1:ℕ) ≠ 0), Nat.div_one, Nat.mod_one, digitSum]
  simp; omega

private def grow : ℕ → ℕ
  | 0 => 3
  | n+1 => grow n * (grow n + 1)

private lemma grow_ge (n : ℕ) : n+3 ≤ grow n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [grow]
    have h : 1 ≤ grow n := by omega
    have h' := Nat.mul_le_mul_right (grow n + 1) h
    omega

lemma integerLimits (k : ℕ) (hk : 2 ≤ k) :
    ∃ x : ℕ → ℝ, IsOrbit x ∧ Tendsto x atTop (nhds (k : ℝ)) := by
  let h := k-1
  have hh : 0 < h := by dsimp [h]; omega
  have hhk : h+1=k := by dsimp [h]; omega
  let d := fun n => h*grow n
  have hdn (n : ℕ) : n+3 ≤ d n := le_trans (grow_ge n) (Nat.le_mul_of_pos_left _ hh)
  have hdp (n : ℕ) : 0 < d n := by have := hdn n; omega
  let x := fun n => (k : ℝ) - 1 / (d n : ℝ)
  refine ⟨x, ?_, ?_⟩
  · intro n
    let b := d n
    have hb : 3 ≤ b := by dsimp [b]; have := hdn n; omega
    have hbr : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
    have hhr : (0:ℝ)<h := by exact_mod_cast hh
    have hgr : (0:ℝ)<grow n := by exact_mod_cast (by have := grow_ge n; omega : 0<grow n)
    have he : (k:ℝ) = (h:ℝ)+1 := by exact_mod_cast hhk.symm
    refine ⟨b-1+b*h,b,by omega,by omega,?_,?_⟩
    · change (k:ℝ) - 1 / (b:ℝ) = _
      simp only [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, Nat.cast_mul, he]
      field_simp <;> push_cast <;> dsimp [b,d] <;> push_cast <;> ring
    · rw [digitSum_special b h hb]
      change (k:ℝ)-1/(↑(h*(grow n*(grow n+1))):ℝ) = (k:ℝ)-1/(↑(h*grow n):ℝ)+1/(↑(h+h*grow n):ℝ)
      push_cast
      field_simp; ring
  · have hdlim : Tendsto d atTop atTop := tendsto_atTop.2 (fun a => eventually_atTop.2 ⟨a, fun n hn => by have := hdn n; omega⟩)
    have hR : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hdlim
    simpa [x, one_div] using (tendsto_const_nhds (x := (k:ℝ))).sub (tendsto_inv_atTop_zero.comp hR)


end OMA.S_mo_429432

theorem OMA.solution : type_of% @OMA.S_mo_429432.main :=
  ⟨OMA.S_mo_429432.finiteLimit, OMA.S_mo_429432.integerLimits⟩
