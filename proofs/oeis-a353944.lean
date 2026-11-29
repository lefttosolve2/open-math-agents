import OMAStatements.S_oeis_a353944

-- Problem: A353944 a(n) ~ Bell(n) via log-convex Bell convolution bound
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a353944.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A353944

open Finset

private def bellTable : List ℕ := [1,
    1 + 0,
    1 + 1,
    3 + 2,
    9 + 6,
    34 + 18,
    132 + 71,
    610 + 267,
    2929 + 1211,
    15604 + 5543,
    87310 + 28665,
    526274 + 152296,
    3325946 + 887651,
    22270254 + 5374183,
    155986944 + 34912378,
    1146627256 + 236331289,
    8787134873 + 1693007274,
    70227355786 + 12637514018,
    583161239732 + 98915566427,
    5027823752930 + 804918452127,
    44899767806134 + 6824390429238,
    414877525216196 + 59992290940555,
    3959806750825202 + 546908987622121,
    38996757506464858 + 5155248348619488,
    395743830189684984 + 50215039105120305,
    4134132167169618654 + 504458165060380699,
    44409120984298440176 + 5222125539320316098,
    490089130849124303512 + 55627917086935685877,
    5551321281167008423580 + 609218123432926228875,
    64487828981064181822866 + 6851972957796093368306,
    767670889357282713474316 + 79078125154526618975831,
    9357719961772406479785218 + 935638984453970005310435,
    116723935810980643577307153 + 11340734238928070241618491,
    1488885427324377488515464268 + 140710465521630118249263879,
    19409092769728507011114654630 + 1785946618911853451274002169,
    258427235387034514551335678034 + 23172967632525752012004748536,
    3512528346932119267329561551766 + 307186382962699072645964129551,
    48710437483371634741672077390190 + 4157928725178813160273498234751,
    688855715393447008073822633888464 + 57434176702178322449276906750682,
    9929621636811959442098429653267608 + 809201693962733390670428333157601,
    145827451235163029650570872696209874 + 11623137156041901638753472006321193,
    2181027775187699249448289553449097242 + 170124732552918378752404523794691746,
    33206272755564126433352928304570138084 + 2536276443308490858000580352056504483,
    514453088766907517876268005983271782850 + 38497030030257966445446687297465984535,
    8107281880419534185855890533138016452498 + 594681546967520903167709998717780696378,
    129913033801486749509569020753247867155724 + 9345471464776920092778033240406212537691,
    2116063886857898272504642248792905915502378 + 149354332476595730423842195912486360655977,
    35023552874407642653133734882288381060715658 + 2426506628053868543371607214143129059459024,
    588856577720655564003638008989233065746987838 + 40063218582462851416572445082616471999027923,
    10054135162475700791465765928668446419844723198 + 672001992097657608876449589921556214072524083,
    174276496158207345683359376613552299152445361472 + 11447772612870924754898390568356618346776491298,
    3065982682753614450324503011865786117410780765584 + 198001187250497074532448818325796407008475053893,
    54729283139069691165741866611078928241848494935560 + 3476054885126181619722760452139670907655477190903,
    991004679958983779158845590209050242623605524298402 + 61923838055730386948935707812533292304797189943730,
    18198194155591910053017752430063664670752820762630308 + 1119093433553708212711197639221838586597012087671703,
    338822412221504477495372316651285820114980869307294210 + 20511673747118353546587871946757840950407857651785627,
    6394483357182350275330401245863881004269728061874810972 + 381201963463474047251081822507538741709325154393949328,
    122300996022664332727601504665402387869232653169711639804 + 7181665924842631735015075968403613048258949439660877391,
    2370012938366358284190766634617603841083086271877539372734 + 137123420617937830370019992819971101169929351568082953529,
    46523859976856951192472711373653433144839214400422977265442 + 2652883359452670466528232778971463708751803848496191602376,
    924945494603175371400501011184733011609365098198548612510346 + 51993812863832181586493055776942443940881249558925870048291,
    18620263618324870309541512978307286070466220069266293841334318 + 1032100853223071172572715411015503892879453391407076721043927,
    379490919896068750222217190864466144645324533412652501100702112 + 20746384925386036008305628370201400290202429647587581168557626,
    7828562031307195994603880822011045325513310710153170641092582960 + 422209669098428895308575902293692702936879424183940302724590001]

private def entry (n : ℕ) := bellTable.getD n 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma table_rec : ∀ i : Fin 63, entry (i.val+1) =
    ∑ k ∈ Iic i.val, Nat.fast_choose i.val k * entry (i.val-k) := by
  decide

private lemma entry_eq {n : ℕ} (hn : n < 64) : entry n = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Nat.bell_zero]; rfl
    | succ j =>
      have hj : j < 63 := by omega
      rw [table_rec ⟨j, hj⟩, Nat.bell_succ]
      apply sum_congr rfl
      intro k hk
      change Nat.fast_choose j k * entry (j-k) = j.choose k * Nat.bell (j-k)
      rw [← Nat.choose_eq_fast_choose, ih (j-k) (by omega) (by omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma table_bound : ∀ i : Fin 64,
    (∑ k ∈ Ico 1 i.val, entry k * entry (i.val-k)) ≤ entry i.val := by
  decide

lemma small_conv_le {n : ℕ} (hn : n < 64) :
    (∑ k ∈ Ico 1 n, Nat.bell k * Nat.bell (n-k)) ≤ Nat.bell n := by
  rw [← entry_eq hn]
  refine (le_of_eq ?_).trans (table_bound ⟨n, hn⟩)
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_Ico.mp hk).2
  change Nat.bell k * Nat.bell (n-k) = entry k * entry (n-k)
  rw [entry_eq (by omega : k < 64), entry_eq (by omega : n-k < 64)]

end A353944

namespace A353944

open Finset Filter Topology

private def binSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range (n+1), n.choose k * f k

private theorem binBell (n : ℕ) : (n+1).bell = binSum n Nat.bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, binSum]
  rw [← sum_range_reflect (fun k => n.choose k * k.bell) (n+1)]
  apply sum_congr rfl
  intro k hk
  simp only [Nat.add_sub_cancel] 
  rw [Nat.choose_symm (by simpa only [mem_range, Nat.lt_succ_iff] using hk : k ≤ n)]

private theorem binShift (n : ℕ) (f : ℕ → ℕ) :
    binSum (n+1) f = binSum n (fun k => f k + f (k+1)) := by
  have h : (∑ k ∈ range (n+1), n.choose (k+1) * f (k+1)) + f 0 =
      ∑ k ∈ range (n+1), n.choose k * f k := by
    have e := sum_range_succ' (fun k => n.choose k * f k) (n+1)
    rw [sum_range_succ] at e
    simpa using e.symm
  unfold binSum
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, one_mul, add_mul, mul_add,
    sum_add_distrib]
  omega

private theorem bellConvex (n : ℕ) :
    (n+1).bell ^ 2 ≤ n.bell * (n+2).bell := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      change (m+1+1).bell ^ 2 ≤ (m+1).bell * (m+1+1+1).bell
      rw [binBell (m+1), binBell m, binBell (m+1+1)]
      rw [binShift (m+1), binShift m, binShift m]
      unfold binSum
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
        (fun _ _ => Nat.zero_le _)
      intro i hi
      have hh := ih i (mem_range.mp hi)
      change (m.choose i * (i.bell + (i+1).bell)) ^ 2 ≤
        (m.choose i * i.bell) * (m.choose i * ((i.bell + (i+1).bell) +
          ((i+1).bell + (i+2).bell)))
      calc
        _ ≤ m.choose i ^ 2 * (i.bell ^ 2 + 2*i.bell*(i+1).bell + i.bell*(i+2).bell) := by
          rw [mul_pow]
          apply Nat.mul_le_mul_left
          nlinarith only [hh]
        _ = _ := by ring

private theorem bellTerm {n k : ℕ} (hk : k ≤ n) :
    n.choose k * (n-k).bell ≤ (n+1).bell := by
  rw [Nat.bell_succ]
  exact single_le_sum (f := fun i => n.choose i * (n-i).bell) (fun i _ => Nat.zero_le _) (mem_Iic.mpr hk)

private theorem bellNonzero (n : ℕ) : 0 < n.bell := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := bellTerm (n := n) (k := 0) (by omega)
    simpa using lt_of_lt_of_le ih (by simpa using hh : n.bell ≤ (n+1).bell)

private noncomputable def bellRatio (n : ℕ) : ℝ := (n+1).bell / (n.bell : ℝ)

private theorem ratioMono : Monotone bellRatio := by
  apply monotone_nat_of_le_succ
  intro n
  unfold bellRatio
  rw [div_le_div_iff₀ (by exact_mod_cast bellNonzero n) (by exact_mod_cast bellNonzero (n+1))]
  exact_mod_cast (by nlinarith only [bellConvex n] :
    (n+1).bell * (n+1).bell ≤ (n+2).bell * n.bell)

private theorem bellTransfer {i j : ℕ} (h : i ≤ j) :
    (i+1).bell * j.bell ≤ i.bell * (j+1).bell := by
  have hh := ratioMono h
  unfold bellRatio at hh
  rw [div_le_div_iff₀ (by exact_mod_cast bellNonzero i) (by exact_mod_cast bellNonzero j)] at hh
  simpa only [mul_comm (i.bell) _] using (by exact_mod_cast hh :
    (i+1).bell * j.bell ≤ (j+1).bell * i.bell)

private theorem bellMiddle {d i j : ℕ} (hi : d ≤ i) (hj : d ≤ j) :
    i.bell * j.bell ≤ d.bell * (i+j-d).bell := by
  wlog h : i ≤ j generalizing i j
  · simpa [mul_comm, Nat.add_comm] using this hj hi (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction e generalizing j with
  | zero => simp
  | succ e ih =>
    have ht := bellTransfer (show d+e ≤ j by omega)
    have hv := ih (j := j+1) (by omega) (by omega) (by omega)
    calc
      _ ≤ (d+e).bell * (j+1).bell := ht
      _ ≤ _ := by simpa only [show d + e + (j+1) = d + (e+1) + j by omega] using hv

private theorem conv_split {n : ℕ} (hn : 6 ≤ n) :
    (∑ k ∈ Ico 1 n, k.bell * (n-k).bell) ≤
    2*(n-1).bell + 4*(n-2).bell + 5*n*(n-3).bell := by
  have hx : ∀ k ∈ Ico 1 n, k.bell * (n-k).bell ≤
      (if k = 1 then (n-1).bell else 0) +
      (if k = n-1 then (n-1).bell else 0) +
      (if k = 2 then 2*(n-2).bell else 0) +
      (if k = n-2 then 2*(n-2).bell else 0) + 5*(n-3).bell := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    by_cases e₁ : k = 1
    · subst k; simp [Nat.bell_one]; omega
    by_cases e₂ : k = n-1
    · subst k; simp [show n-(n-1) = 1 by omega, e₁]; omega
    by_cases e₃ : k = 2
    · subst k; simp [e₁, e₂]; omega
    by_cases e₄ : k = n-2
    · subst k; simp [e₁, e₂, e₃, show n-(n-2) = 2 by omega, mul_comm]
    have h := bellMiddle (d := 3) (i := k) (j := n-k) (by omega) (by omega)
    simpa [e₁,e₂,e₃,e₄, show k+(n-k) = n by omega, show Nat.bell 3 = 5 by rw [show 3 = 2+1 by rfl, binBell]; norm_num [binSum, sum_range_succ, Nat.choose]] using h
  have h := sum_le_sum hx
  simp only [sum_add_distrib, sum_ite_eq', mem_Ico, sum_const, Nat.card_Ico, nsmul_eq_mul] at h
  simp only [if_pos (by omega : 1 ≤ 1 ∧ 1 < n), if_pos (by omega : 1 ≤ n-1 ∧ n-1 < n),
    if_pos (by omega : 1 ≤ 2 ∧ 2 < n), if_pos (by omega : 1 ≤ n-2 ∧ n-2 < n)] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (5*(n-3).bell) (show n-1 ≤ n by omega)]

theorem conv_scaled {m n : ℕ} (hm : 0 < m) (hn : 40*m^2 ≤ n) :
    m * (∑ k ∈ Ico 1 n, k.bell * (n-k).bell) ≤ n.bell := by
  have hm2 : m ≤ m^2 := by nlinarith only [Nat.mul_le_mul_left m (show 1 ≤ m by omega)]
  have h6 : 6 ≤ n := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
  subst n
  have h₁ := bellTerm (n := t+2) (k := 1) (by omega)
  have h₂ := bellTerm (n := t+2) (k := 2) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel, show t+2-1 = t+1 by omega] at h₁ h₂
  have hx : (6*m)^2 ≤ t+2 := by nlinarith
  have ha : (6*m*(t+2).bell)^2 ≤ (t+3).bell^2 := calc
    _ ≤ (6*m)^2 * ((t+1).bell*(t+3).bell) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (bellConvex (t+1))
    _ ≤ (t+2)*((t+1).bell*(t+3).bell) := Nat.mul_le_mul_right _ hx
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (t+3).bell h₁]
  have ha' : 6*m*(t+2).bell ≤ (t+3).bell := by nlinarith only [ha]
  have hb : 12*m*(t+1).bell ≤ (t+3).bell :=
    (Nat.mul_le_mul_right _ (by omega : 12*m ≤ t+2)).trans h₁
  have htt : 32*m ≤ t+1 := by omega
  have hd : 15*m*(t+3) ≤ (t+2).choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
    have hs := Nat.mul_le_mul_left (t+2) htt
    have hr := Nat.mul_le_mul_left m (by omega : 30*(t+3) ≤ 32*(t+2))
    simpa only [show t+2-1 = t+1 by omega] using (by nlinarith only [hs, hr] :
      15*m*(t+3)*2 ≤ (t+2)*(t+1))
  have hc := (Nat.mul_le_mul_right t.bell hd).trans h₂
  have ht := Nat.mul_le_mul_left m (conv_split h6)
  simp only [show t+3-1=t+2 by omega, show t+3-2=t+1 by omega, Nat.add_sub_cancel] at ht
  nlinarith only [ht, ha', hb, hc]

theorem conv_small : Tendsto (fun n : ℕ =>
    ((∑ k ∈ Ico 1 n, k.bell * (n-k).bell : ℕ) : ℝ) / n.bell) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : 0 < m := by
    exact_mod_cast (lt_trans (one_div_pos.mpr hε) hm)
  refine ⟨40*m^2, ?_⟩
  intro n hn
  have hb : (0 : ℝ) < n.bell := by exact_mod_cast bellNonzero n
  have hh := conv_scaled hm0 hn
  have hhr : (m : ℝ) * ((∑ k ∈ Ico 1 n, k.bell * (n-k).bell : ℕ) : ℝ) ≤ n.bell := by
    exact_mod_cast hh
  have hp : (1 : ℝ) < ε * m := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hb]
  by_contra! hbad
  have hh' := mul_le_mul_of_nonneg_left hbad (by positivity : (0 : ℝ) ≤ m)
  nlinarith only [hhr, mul_lt_mul_of_pos_right hp hb, hh']

end A353944

namespace A353944

open PowerSeries Finset OMA.S_oeis_a353944

noncomputable def remainderSeries (a : ℕ → ℤ) (m : ℕ) : PowerSeries ℤ :=
  (∏ i ∈ Icc 1 m, (1 - C (a i) * X ^ i)) * bellSeries

noncomputable def remCoeff (a : ℕ → ℤ) (m n : ℕ) : ℤ :=
  coeff n (remainderSeries a m)

lemma rem_start (a : ℕ → ℤ) (n : ℕ) : remCoeff a 0 n = Nat.bell n := by
  simp [remCoeff, remainderSeries, bellSeries]

lemma rem_step (a : ℕ → ℤ) (m n : ℕ) (h : m+1 ≤ n) :
    remCoeff a (m+1) n = remCoeff a m n - a (m+1) * remCoeff a m (n-(m+1)) := by
  have he : remainderSeries a (m+1) =
      remainderSeries a m - C (a (m+1)) * (X ^ (m+1) * remainderSeries a m) := by
    unfold remainderSeries
    rw [prod_Icc_succ_top (by omega : 1 ≤ m+1)]
    ring
  simp only [remCoeff, he, map_sub, coeff_C_mul, coeff_X_pow_mul', if_pos h]

lemma rem_known {a : ℕ → ℤ} (ha : IsA353944 a) {n m : ℕ} (h : n ≤ m) :
    remCoeff a m n = if n = 0 then 1 else 0 := ha m n h

lemma rem_diagonal {a : ℕ → ℤ} (ha : IsA353944 a) (m : ℕ) :
    a (m+1) = remCoeff a m (m+1) := by
  have h := rem_step a m (m+1) le_rfl
  rw [rem_known ha le_rfl, if_neg (Nat.succ_ne_zero m), Nat.sub_self,
    rem_known ha (Nat.zero_le m), if_pos rfl, mul_one] at h
  omega

lemma unique_positive {a b : ℕ → ℤ} (ha : IsA353944 a) (hb : IsA353944 b)
    (n : ℕ) (hn : 0 < n) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [rem_diagonal ha, rem_diagonal hb]
    unfold remCoeff remainderSeries
    congr 2
    apply prod_congr rfl
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    rw [ih i (by omega) (by omega)]

def bellMass (m n : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 m, Nat.bell i * Nat.bell (n-i)

def bellConv (n : ℕ) : ℕ :=
  ∑ i ∈ Ico 1 n, Nat.bell i * Nat.bell (n-i)

lemma mass_step (m n : ℕ) : bellMass (m+1) n =
    bellMass m n + Nat.bell (m+1) * Nat.bell (n-(m+1)) := by
  exact sum_Icc_succ_top (by omega) _

lemma mass_le_conv {m n : ℕ} (h : m < n) : bellMass m n ≤ bellConv n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rcases mem_Icc.mp hi with ⟨h₁, h₂⟩
    exact mem_Ico.mpr ⟨h₁, by omega⟩
  · intros
    exact Nat.zero_le _

lemma rem_bounds {a : ℕ → ℤ} (ha : IsA353944 a)
    (hc : ∀ n, bellConv n ≤ Nat.bell n) (n m : ℕ) :
    0 ≤ remCoeff a m n ∧ remCoeff a m n ≤ Nat.bell n ∧
      (m < n → (Nat.bell n : ℤ) ≤ remCoeff a m n + bellMass m n) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hm : n ≤ m
    · rw [rem_known ha hm]
      split_ifs with hz
      · subst n
        simp
      · exact ⟨le_rfl, by positivity, by omega⟩
    · have aux : ∀ j < n, remCoeff a j n ≤ Nat.bell n ∧
          (Nat.bell n : ℤ) ≤ remCoeff a j n + bellMass j n := by
        intro j hj
        induction j with
        | zero => simp [rem_start, bellMass]
        | succ j prev =>
          have hp := prev (by omega)
          have hjb := ih (j+1) hj j
          rw [← rem_diagonal ha] at hjb
          have hr := ih (n-(j+1)) (by omega) j
          have hp₀ := mul_nonneg hjb.1 hr.1
          have hp₁ := mul_le_mul hjb.2.1 hr.2.1 hr.1 (by positivity)
          rw [rem_step a j n (by omega), mass_step, Nat.cast_add, Nat.cast_mul]
          omega
      obtain ⟨hu, hl⟩ := aux m (by omega)
      have hc' : (bellMass m n : ℤ) ≤ Nat.bell n := by
        exact_mod_cast (mass_le_conv (by omega : m < n)).trans (hc n)
      exact ⟨by omega, hu, fun _ => hl⟩

lemma coefficient_error {a : ℕ → ℤ} (ha : IsA353944 a)
    (hc : ∀ n, bellConv n ≤ Nat.bell n) {n : ℕ} (hn : 0 < n) :
    0 ≤ a n ∧ a n ≤ Nat.bell n ∧ (Nat.bell n : ℤ) - a n ≤ bellConv n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hb := rem_bounds ha hc (m+1) m
  rw [← rem_diagonal ha] at hb
  have hl := hb.2.2 (Nat.lt_succ_self m)
  have hu : (bellMass m (m+1) : ℤ) ≤ bellConv (m+1) := by
    exact_mod_cast mass_le_conv (Nat.lt_succ_self m)
  exact ⟨hb.1, hb.2.1, (show (Nat.bell (m+1) : ℤ) - a (m+1) ≤ bellConv (m+1) by omega)⟩

open Filter Topology

lemma equivalent_of_convolution {a : ℕ → ℤ} (ha : IsA353944 a)
    (hc : ∀ n, bellConv n ≤ Nat.bell n)
    (ht : Tendsto (fun n => (bellConv n : ℝ) / Nat.bell n) atTop (𝓝 0)) :
    Asymptotics.IsEquivalent atTop (fun n => (a n : ℝ)) (fun n => (Nat.bell n : ℝ)) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => -((bellConv n : ℝ) / Nat.bell n))
        (h := fun _ => (0 : ℝ)) (by simpa using ht.neg) tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have he := (coefficient_error ha hc hn).2.2
      have he' : -(bellConv n : ℝ) ≤ (a n : ℝ) - (Nat.bell n : ℝ) := by
        have : (Nat.bell n : ℝ) - a n ≤ bellConv n := by exact_mod_cast he
        linarith
      rw [← neg_div]
      exact div_le_div_of_nonneg_right he' (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have he : (a n : ℝ) ≤ Nat.bell n := by exact_mod_cast (coefficient_error ha hc hn).2.1
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    intro hz
    obtain ⟨hal, hau, _⟩ := coefficient_error ha hc hn
    change (a n : ℝ) - (Nat.bell n : ℝ) = 0
    change (Nat.bell n : ℝ) = 0 at hz
    have hal' : (0 : ℝ) ≤ a n := by exact_mod_cast hal
    have hau' : (a n : ℝ) ≤ Nat.bell n := by exact_mod_cast hau
    linarith

end A353944

theorem OMA.solution : type_of% @OMA.S_oeis_a353944.main := by
  intro a ha
  apply A353944.equivalent_of_convolution ha
  · intro n
    by_cases hn : n < 64
    · exact A353944.small_conv_le hn
    · simpa [A353944.bellConv] using
        (A353944.conv_scaled (n := n) (m := 1) (by decide) (by norm_num; omega))
  · exact A353944.conv_small
