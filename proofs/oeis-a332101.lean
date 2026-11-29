import OMAStatements.S_oeis_a332101

-- Problem: oeis-a332101
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a332101.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A332101

def witnessN : ℕ := 825938178725862470668731143853500055770827366427774395569242416121947420931438276432101429051717195553612323601798832846355583992322952343538822134069965039223614070919286865817634667434475142051826747655585028110155598130153493113423366879864589933523243147286414596703368678554144766303539160428257852463856280045877280683594018
def witnessP : ℕ := 2383153829057328247569434121550547295705376899784224413848232377503663288309936183288211083757967009697090786592945706393125350941528674850802503159882926607317387843590964719479361164988788733185348877756978004745334400150209060289276645538590800676408035615804839869621112379691761651672173609482508970267049685113823373707339171
def witnessM : ℕ := (witnessP + 3) / 2

private def oddDen (i : ℕ) := 3 ^ (2*i+1) * (2*i+1)

private def logSum (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => logSum b i + b / oddDen i

private noncomputable def logPart (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (1/3 : ℝ)^(2*j+1) / (2*(j:ℝ)+1)

private theorem partBound (b i : ℕ) :
    (logSum b i : ℝ) ≤ b * logPart i ∧
    (b : ℝ) * logPart i ≤ logSum b i + (i:ℝ) := by
  induction i with
  | zero => simp [logSum, logPart]
  | succ i ih =>
    have hd : 0 < oddDen i := by unfold oddDen; positivity
    have hd' : (0:ℝ) < oddDen i := by exact_mod_cast hd
    have hlo := Nat.div_mul_le_self b (oddDen i)
    have hhi := Nat.lt_mul_div_succ b hd
    have h1 : ((b / oddDen i : ℕ):ℝ) ≤ (b:ℝ)/oddDen i := by
      apply (le_div_iff₀ hd').mpr
      exact_mod_cast hlo
    have h2 : (b:ℝ)/oddDen i ≤ ((b / oddDen i : ℕ):ℝ) + 1 := by
      apply (div_le_iff₀ hd').mpr
      rw [mul_comm]
      exact_mod_cast hhi.le
    have ident : (b:ℝ) * ((1/3 : ℝ)^(2*i+1)/(2*(i:ℝ)+1)) = b/oddDen i := by
      simp [oddDen, div_eq_mul_inv, mul_assoc, mul_comm]
    have step : (b:ℝ)*logPart (i+1) = b*logPart i + b/oddDen i := by
      simpa only [logPart, Finset.sum_range_succ, mul_add] using
        congrArg (fun z => (b:ℝ)*logPart i + z) ident
    rw [step, logSum]
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private def logScale (i : ℕ) : ℕ := 3 ^ (2*i+1)

private theorem logBound (i : ℕ) :
    (logSum (logScale i) i : ℝ) ≤ logScale i * (Real.log 2 / 2) ∧
    (logScale i : ℝ) * (Real.log 2 / 2) ≤ logSum (logScale i) i + (i:ℝ) + 2 := by
  have h1 := Real.sum_range_le_log_div (x := (1/3:ℝ)) (by norm_num) (by norm_num) i
  have h2 := Real.log_div_le_sum_range_add (x := (1/3:ℝ)) (by norm_num) (by norm_num) i
  have arg : (1+(1/3:ℝ))/(1-1/3) = 2 := by norm_num
  rw [arg] at h1 h2
  change logPart i ≤ 1/2 * Real.log 2 at h1
  change 1/2 * Real.log 2 ≤ logPart i + (1/3:ℝ)^(2*i+1)/(1-(1/3)^2) at h2
  have sc : (0:ℝ) ≤ logScale i := by positivity
  have err : (logScale i : ℝ) * ((1/3:ℝ)^(2*i+1)/(1-(1/3)^2)) ≤ 2 := by
    simp [logScale, mul_div_assoc']
    norm_num
  have r := partBound (logScale i) i
  have l := mul_le_mul_of_nonneg_left h1 sc
  have u := mul_le_mul_of_nonneg_left h2 sc
  constructor <;> linarith

private theorem roundFromBounds (n k lo hi d c h : ℕ) (x : ℝ)
    (hx : 0 < x) (hd : 0 < d)
    (hl : (c:ℝ) ≤ d*(x/2)) (hu : (d:ℝ)*(x/2) ≤ c+(h:ℝ))
    (e1 : lo*(c+h) < n*d) (e2 : n*d < hi*c)
    (hk1 : lo+1 = 2*k) (hk2 : hi = 2*k+1) :
    ⌊(n:ℝ)/x+1/2⌋ = (k:ℤ) := by
  have ds : (0:ℝ) < d := by exact_mod_cast hd
  have l : (lo:ℝ)*(x/2) < n := by
    apply (mul_lt_mul_iff_left₀ ds).mp
    calc
      _ = (lo:ℝ)*(d*(x/2)) := by ring
      _ ≤ lo*((c:ℝ)+h) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ < _ := by exact_mod_cast e1
  have u : (n:ℝ) < hi*(x/2) := by
    apply (mul_lt_mul_iff_left₀ ds).mp
    calc
      _ < (hi:ℝ)*c := by exact_mod_cast e2
      _ ≤ hi*(d*(x/2)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  have s : (lo:ℝ)+1 = 2*k := by exact_mod_cast hk1
  have t : (hi:ℝ) = 2*k+1 := by exact_mod_cast hk2
  apply Int.floor_eq_iff.mpr
  change (k:ℝ) ≤ n/x+1/2 ∧ n/x+1/2 < k+1
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hx]
    nlinarith only [l, congrArg (fun z : ℝ => z*x) s]
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hx]
    nlinarith only [u, congrArg (fun z : ℝ => z*x) t]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem rounding :
    (⌊(witnessN : ℝ) / Real.log 2 + 1 / 2⌋ : ℤ).toNat + 2 = witnessM := by
  have bounds := logBound 1106
  let k := (witnessP - 1)/2
  have f := roundFromBounds witnessN k (witnessP-2) witnessP (logScale 1106)
    (logSum (logScale 1106) 1106) 1108 (Real.log 2) (Real.log_pos (by norm_num))
    (by decide) bounds.1 (by linarith only [bounds.2]) (by decide) (by decide)
    (by decide) (by decide)
  rw [f, Int.toNat_natCast]
  decide

open Finset

def scale : ℕ := 2^3348

def rounded (u : ℕ) : ℕ := (u + (scale - 1)) >>> 3348

def loop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v
  | fuel + 1, h, a, v =>
    loop fuel (h / 2) (rounded (a*a)) (if h % 2 = 0 then v else rounded (v*a))

def bound (n m j : ℕ) : ℕ :=
  loop 1100 n ((scale * (m-j) + (m-1)) / m) scale

theorem ceil_ge (u d : ℕ) (hd : 0 < d) : u ≤ ((u + (d-1))/d)*d := by
  have h := Nat.mod_lt (u + (d-1)) hd
  have h' := Nat.mod_add_div (u + (d-1)) d
  rw [Nat.mul_comm d] at h'
  omega

theorem scale_pos : 0 < scale := pow_pos (by decide) _

def val (u : ℕ) : ℚ := u / (scale : ℚ)

theorem val_nonneg (u : ℕ) : 0 ≤ val u := by unfold val; positivity

theorem val_rounded (a b : ℕ) : val a * val b ≤ val (rounded (a*b)) := by
  have hs : (0:ℚ) < scale := by exact_mod_cast scale_pos
  have h : a*b ≤ rounded (a*b)*scale := by
    simpa [rounded, Nat.shiftRight_eq_div_pow, scale] using ceil_ge (a*b) scale scale_pos
  have h' : (a:ℚ)*b ≤ (rounded (a*b):ℚ)*scale := by exact_mod_cast h
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hs hs) hs).2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right h' hs.le

theorem loop_upper (f h a v : ℕ) (hh : h < 2^f) :
    val v * val a ^ h ≤ val (loop f h a v) := by
  induction f generalizing h a v with
  | zero =>
    have : h = 0 := by simpa using hh
    simp [this, loop]
  | succ f ih =>
    have hsmall : h/2 < 2^f := by rw [pow_succ] at hh; omega
    have split := Nat.mod_add_div h 2
    have square : val a ^ 2 ≤ val (rounded (a*a)) := by
      simpa [pow_two] using val_rounded a a
    have sqpow := pow_le_pow_left₀ (sq_nonneg (val a)) square (h/2)
    simp only [loop]
    split_ifs with he
    · apply le_trans _ (ih _ _ _ hsmall)
      apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
      conv_lhs => rw [show h = 2 * (h/2) by omega, pow_mul]
      exact sqpow
    · apply le_trans _ (ih _ _ _ hsmall)
      calc
        _ = (val v * val a) * (val a ^ 2)^(h/2) := by
          conv_lhs => rw [show h = 2*(h/2)+1 by omega, pow_succ, pow_mul]
          ring
        _ ≤ _ := mul_le_mul (val_rounded _ _) sqpow (by positivity) (val_nonneg _)

def term (n m j : ℕ) : ℚ := (((m-j : ℕ) : ℚ) / m)^n

theorem term_upper (n m j : ℕ) (hm : 0 < m) (hn : n < 2^1100) :
    term n m j ≤ val (bound n m j) := by
  have hs : (0:ℚ) < scale := by exact_mod_cast scale_pos
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  let a := (scale*(m-j)+(m-1))/m
  have ha : scale*(m-j) ≤ a*m := ceil_ge _ _ hm
  have hx : ((m-j : ℕ):ℚ)/m ≤ val a := by
    apply (div_le_div_iff₀ hm' hs).2
    rw [mul_comm]
    exact_mod_cast ha
  have h := loop_upper 1100 n a scale hn
  rw [show val scale = 1 by exact div_self hs.ne', one_mul] at h
  change (((m-j:ℕ):ℚ)/m)^n ≤ val (loop 1100 n a scale)
  exact le_trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hm'.le) hx n) h

structure Pack where
  v : ℕ
  r : ℕ
  s : ℕ
  sum : ℕ

def pack (R S C : ℕ) : ℕ → Pack
  | 0 => ⟨scale, R, S, 0⟩
  | j+1 =>
    let p := pack R S C j
    let v := rounded (p.v*p.r)
    ⟨v, rounded (p.r*p.s), rounded (p.s*C), p.sum+v⟩

def firstRatio (x : ℚ) := (x-1)/x

def secondRatio (x : ℚ) := x*(x-2)/(x-1)^2

def thirdBound (x : ℚ) := 1-2/x^3

private theorem firstStep (x : ℚ) (hx : 3 ≤ x) :
    firstRatio (x-1) = firstRatio x * secondRatio x := by
  unfold firstRatio secondRatio
  field_simp [show x ≠ 0 by linarith, show x-1 ≠ 0 by linarith]
  ring

private theorem secondStep (x m : ℚ) (hx : 3 ≤ x) (hm : x ≤ m) :
    secondRatio (x-1) ≤ secondRatio x * thirdBound m := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x-1 ≠ 0 := by linarith
  have h3 : x-2 ≠ 0 := by linarith
  have h4 : x-1-1 ≠ 0 := by linarith
  have ident : secondRatio x * thirdBound x - secondRatio (x-1) =
      (3*x-4)^2 / (x^2*(x-1)^2*(x-2)^2) := by
    unfold secondRatio thirdBound
    field_simp [h1, h2, h3, h4]
    ring
  have hpos : 0 ≤ secondRatio x := by
    unfold secondRatio
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hmono : thirdBound x ≤ thirdBound m := by
    unfold thirdBound
    have hx0 : 0 < x := by linarith
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left hmono hpos)
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem roundedUpper (x y : ℚ) (a b : ℕ)
    (hx : x ≤ val a) (hy : y ≤ val b) (hy0 : 0 ≤ y) :
    x*y ≤ val (rounded (a*b)) :=
  (mul_le_mul hx hy hy0 (val_nonneg _)).trans (val_rounded a b)

private theorem packingInvariant (n m R S C : ℕ)
    (hR : firstRatio m ^ n ≤ val R)
    (hS : secondRatio m ^ n ≤ val S)
    (hC : thirdBound m ^ n ≤ val C) (j : ℕ) (hj : j+3 ≤ m) :
    term n m j ≤ val (pack R S C j).v ∧
    firstRatio ((m:ℚ)-j)^n ≤ val (pack R S C j).r ∧
    secondRatio ((m:ℚ)-j)^n ≤ val (pack R S C j).s ∧
    ∑ k ∈ range j, term n m (k+1) ≤ val (pack R S C j).sum := by
  induction j with
  | zero =>
    have hm : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hs : (scale:ℚ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((m:ℚ)/m)^n ≤ (scale:ℚ)/scale
      rw [div_self hm, one_pow, div_self hs]
    · simpa only [Nat.cast_zero, sub_zero, pack] using hR
    · simpa only [Nat.cast_zero, sub_zero, pack] using hS
    · simp only [range_zero, sum_empty]
      exact val_nonneg _
  | succ j ih =>
    obtain ⟨hv,hr,hs,ht⟩ := ih (by omega)
    let x : ℚ := (m:ℚ) - j
    let p := pack R S C j
    have hx : 4 ≤ x := by
      dsimp [x]
      have w : (j:ℚ)+4 ≤ m := by exact_mod_cast hj
      linarith
    have hx0 : 0 < x := by linarith
    have hxle : x ≤ m := by dsimp [x]; simp
    have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hx1 : ((m:ℚ)-(↑(j+1):ℚ)) = x-1 := by dsimp [x]; push_cast; ring
    have hfirst : (0:ℚ) ≤ firstRatio x := div_nonneg (by linarith) hx0.le
    have hsec : (0:ℚ) ≤ secondRatio x :=
      div_nonneg (mul_nonneg hx0.le (by linarith)) (sq_nonneg _)
    have hthird : (0:ℚ) ≤ thirdBound m := by
      unfold thirdBound
      apply sub_nonneg.mpr
      apply (div_le_one (pow_pos (lt_of_lt_of_le hx0 hxle) _)).mpr
      have : (2:ℚ)^3 ≤ (m:ℚ)^3 := by gcongr; linarith
      linarith
    have tv : term n m (j+1) = term n m j * firstRatio x^n := by
      unfold term firstRatio
      rw [← mul_pow, Nat.cast_sub (by omega : j+1 ≤ m), Nat.cast_sub (by omega : j ≤ m), hx1]
      change ((x-1)/(m:ℚ))^n = (x/m*((x-1)/x))^n
      congr 1
      field_simp [hx0.ne', hm0]
    have vnew : term n m (j+1) ≤ val (rounded (p.v*p.r)) := by
      rw [tv]
      exact roundedUpper _ _ _ _ hv hr (pow_nonneg hfirst _)
    refine ⟨vnew, ?_, ?_, ?_⟩
    · rw [hx1, firstStep x (by linarith), mul_pow]
      exact roundedUpper _ _ _ _ hr hs (pow_nonneg hsec _)
    · rw [hx1]
      have nonneg : 0 ≤ secondRatio (x-1) := by
        unfold secondRatio
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      apply le_trans (pow_le_pow_left₀ nonneg (secondStep x m (by linarith) hxle) n)
      rw [mul_pow]
      exact roundedUpper _ _ _ _ hs hC (pow_nonneg hthird _)
    · rw [sum_range_succ]
      change _ ≤ val (p.sum + rounded (p.v*p.r))
      rw [val, Nat.cast_add, add_div]
      exact add_le_add ht vnew

theorem compressed_head (n m R S C J : ℕ)
    (hR : firstRatio m ^ n ≤ val R)
    (hS : secondRatio m ^ n ≤ val S)
    (hC : thirdBound m ^ n ≤ val C) (hJ : J+3 ≤ m) :
    ∑ j ∈ range J, term n m (j+1) ≤ val (pack R S C J).sum :=
  (packingInvariant n m R S C hR hS hC J hJ).2.2.2

theorem tail_term (n m j : ℕ) (hm : 0 < m) (hj : j ≤ m)
    (hbase : term n m 1 ≤ 2/3) : term n m j ≤ (2/3:ℚ)^j := by
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℚ) < m := by linarith
  let b : ℚ := ((m-1:ℕ):ℚ)/m
  have hb : b = 1 + (-(1/(m:ℚ))) := by
    dsimp [b]
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp <;> ring
  have hbern := one_add_mul_le_pow (a := -(1/(m:ℚ))) (by
    have := (div_le_one hmpos).2 hm'
    linarith : -2 ≤ -(1/(m:ℚ))) j
  have hj' : ((m-j:ℕ):ℚ)/m ≤ b^j := by
    rw [hb, Nat.cast_sub hj]
    calc
      _ = 1 + (j:ℚ) * (-(1/(m:ℚ))) := by field_simp <;> ring
      _ ≤ _ := hbern
  calc
    term n m j ≤ (b ^ j)^n := pow_le_pow_left₀ (by positivity) hj' n
    _ = (b^n)^j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := by
      have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hmpos.le
      change b^n ≤ 2/3 at hbase
      exact pow_le_pow_left₀ (pow_nonneg hb0 n) hbase _

theorem normalized_lt (n m J V : ℕ) (hm : J+1 ≤ m) (hf : ∑ j ∈ range J, term n m (j+1) ≤ val V)
    (hb : term n m 1 ≤ 2/3)
    (hc : val V + 3 * (2/3:ℚ)^(J+1) < 1) :
    ∑ j ∈ Ico 1 m, term n m j < 1 := by
  have hh : ∑ j ∈ Ico 1 (J+1), term n m j ≤ val V := by
    rw [sum_Ico_eq_sum_range]
    simpa [Nat.add_comm] using hf
  have ht : ∑ j ∈ Ico (J+1) m, term n m j ≤ ∑ j ∈ Ico (J+1) m, (2/3:ℚ)^j :=
    sum_le_sum fun j hj => tail_term n m j (by omega) (mem_Ico.mp hj).2.le hb
  have hg := geom_sum_Ico_mul_neg (2/3:ℚ) hm
  have hpos : 0 ≤ (2/3:ℚ)^m := by positivity
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ J+1) hm]
  linarith



theorem exclude (n m : ℕ) (hm : 0 < m) (h : ∑ j ∈ Ico 1 m, term n m j < 1) :
    OMA.S_oeis_a332101.firstSum n ≠ m := by
  have href := sum_Ico_reflect (fun k : ℕ => k^n) 1 (show m ≤ m+1 by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at href
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hc : (∑ j ∈ Ico 1 m, (((m-j:ℕ):ℚ) / m)^n) =
      (∑ j ∈ Ico 1 m, ((m-j:ℕ):ℚ)^n) / (m:ℚ)^n := by
    simp [div_pow, sum_div]
  unfold term at h
  rw [hc, div_lt_iff₀ (pow_pos hm' _), one_mul] at h
  have hs : (∑ j ∈ Ico 1 m, (m-j)^n) < m^n := by exact_mod_cast h
  rw [href] at hs
  let s := {k : ℕ | 0 < k ∧ k^n ≤ ∑ i ∈ Ico 1 k, i^n}
  intro he
  change sInf s = m at he
  by_cases hne : s.Nonempty
  · have hx := Nat.sInf_mem hne
    rw [he] at hx
    exact (not_le_of_gt hs) hx.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at he
    omega

theorem cert_lt (T V K : ℕ) (ht : 0 < T)
    (h : V * 3^K + 3 * 2^K * T < T * 3^K) :
    (V:ℚ)/T + 3*(2/3:ℚ)^K < 1 := by
  have ht' : (0:ℚ) < T := by exact_mod_cast ht
  have h3 : (0:ℚ) < 3^K := by positivity
  have hr : (V:ℚ)*3^K + 3*2^K*T < (T:ℚ)*3^K := by exact_mod_cast h
  rw [div_pow]
  field_simp [ht'.ne', h3.ne']
  linarith only [hr]

theorem base_le (n m : ℕ) (hm : 0 < m) (hn : n < 2^1100)
    (h : 3 * bound n m 1 ≤ 2 * scale) : term n m 1 ≤ 2/3 := by
  apply (term_upper n m 1 hm hn).trans
  have hs : (0:ℚ) < scale := by exact_mod_cast scale_pos
  apply (div_le_div_iff₀ hs (by norm_num : (0:ℚ) < 3)).2
  rw [mul_comm]
  exact_mod_cast h


private def startR := bound witnessN witnessM 1
private def denomS := (witnessM - 1)^2
private def startS := bound witnessN denomS 1
private def denomC := witnessM^3
private def startC := bound witnessN denomC 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem sumCertificate :
    (pack startR startS startC 4504).sum * 3^4505 + 3 * 2^4505 * scale < scale * 3^4505 := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem witnessExcluded : OMA.S_oeis_a332101.firstSum witnessN ≠ witnessM := by
  have hn : witnessN < 2^1100 := by decide +kernel
  have hm : 0 < witnessM := by decide
  have r : firstRatio witnessM = ((witnessM-1:ℕ):ℚ)/witnessM := by decide +kernel
  have s : secondRatio witnessM = ((denomS-1:ℕ):ℚ)/denomS := by decide +kernel
  have c : thirdBound witnessM = ((denomC-2:ℕ):ℚ)/denomC := by decide +kernel
  have r' : firstRatio witnessM ^ witnessN ≤ val startR := by
    rw [r]
    exact term_upper _ _ _ hm hn
  have s' : secondRatio witnessM ^ witnessN ≤ val startS := by
    rw [s]
    exact term_upper _ _ _ (by decide : 0 < denomS) hn
  have c' : thirdBound witnessM ^ witnessN ≤ val startC := by
    rw [c]
    exact term_upper _ _ _ (by decide : 0 < denomC) hn
  have hf := compressed_head witnessN witnessM startR startS startC 4504 r' s' c' (by decide)
  have hb : term witnessN witnessM 1 ≤ 2/3 :=
    base_le _ _ hm hn (by decide +kernel)
  have hc := cert_lt _ _ _ scale_pos sumCertificate
  apply exclude _ _ hm
  exact normalized_lt _ _ 4504 _ (by decide) hf hb hc

end A332101

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332101.main) := by
  intro h
  exact A332101.witnessExcluded ((h.1 A332101.witnessN).trans A332101.rounding)
