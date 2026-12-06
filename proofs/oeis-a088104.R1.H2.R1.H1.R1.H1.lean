import OMAReductions.R_oeis_a088104_R1_H2_R1_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

private def covered (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x / 4225

private def factorial664 : ℕ := 2281903083927795826030894145566340291624517144943768004110322670092830730212235595721743111837004701034093798016567380250942003786788433477465154832667628206617310532028941661384729455845463155375697156200171120325080501915575549826996188132229813044833897682623589814923299941560251017298937486329313467916211285121831364599524170373716644335678540185481971563150348784765076750610973699014264735589751632682674001382975341669416169412070638444952943833323546493441320477056058844189522863782953999895545347857882579690478907443252726409467874968395464078657798737133036332416022679534819351003237764900459566942759532439853482479791979578860763871042788434530763995067430768550884065252257444183536582995380347581916820123047011677620714883324822310200985728442127929058601775951463439761856472949793735121782147088124954112281741902462167166231374324664136823662177855889334027017317836063331062456278184643303229911563207177220938847381909736306175600174608985308345098624289963634093967839405680233161203747149437223981214936523660327901610912359782470065633524823474326756662993032083446946358346798547382191400505229418052346612624723217197716819628350068956268022394297290998841658658692809943988528294993251749665772345557885935685636374124951271847490059205909730432624915240345100316587311843987392076127820030830833770999562020531425566381495245923607812155206893795606899818342384505461751748588587244709530828800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
private theorem factorial664_eq : factorial664 = Nat.factorial 664 := by
  decide +kernel

private theorem prime_of_gcd {p : ℕ} (hp : 1 < p) (hbound : p < 665 ^ 2)
    (hgcd : p.gcd factorial664 = 1) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
  have hsmall : p.minFac ≤ 664 := by
    by_contra! hlarge
    have hh := Nat.pow_le_pow_left (show 665 ≤ p.minFac by omega) 2
    exact (not_lt_of_ge (hh.trans hs)) hbound
  have hd := Nat.dvd_factorial (Nat.minFac_pos p) hsmall
  rw [← factorial664_eq] at hd
  have hgd := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hgcd] at hgd
  exact (Nat.minFac_prime (show p ≠ 1 by omega)).ne_one (Nat.dvd_one.mp hgd)

private def check (b a : ℕ) : List ℕ → Bool
  | [] => decide (b ≤ a)
  | p :: ps => decide (1 < p ∧ p < 665 ^ 2 ∧ p.gcd factorial664 = 1 ∧ a < p ∧ 4225 * (p - a) ≤ a) && check b p ps

private theorem covers_of_check (ps : List ℕ) (b a : ℕ) (h : check b a ps = true) :
    covered a b := by
  induction ps generalizing a with
  | nil =>
    intro x hxa hxb
    have hh : b ≤ a := of_decide_eq_true h
    have hh' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hh
    linarith
  | cons p ps ih =>
    rw [check, Bool.and_eq_true_iff] at h
    obtain ⟨hl, ht⟩ := h
    obtain ⟨hp0, hpmax, hgcd, hap, hgap⟩ := of_decide_eq_true hl
    intro x hxa hxb
    by_cases hxp : x < (p : ℝ)
    · refine ⟨p, prime_of_gcd hp0 hpmax hgcd, hxp, ?_⟩
      have hh : ((4225 * (p - a) : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast hgap
      have hg : (4225 : ℝ) * ((p : ℝ) - (a : ℝ)) ≤ (a : ℝ) := by
        simpa [Nat.cast_sub hap.le] using hh
      linarith
    · exact ih p ht x (le_of_not_gt hxp) hxb

private theorem cover_trans {a b c : ℕ} (hab : covered a b) (hbc : covered b c) :
    covered a c := by
  intro x hxa hxc
  by_cases hxb : x < (b : ℝ)
  · exact hab x hxa hxb
  · exact hbc x (le_of_not_gt hxb) hxc

set_option maxRecDepth 8192 in
private theorem block0 : covered 396833 398771 := by
  apply covers_of_check [396919, 396997, 397073, 397153, 397237, 397303, 397379, 397469, 397549, 397643, 397729, 397811, 397897, 397981, 398063, 398149, 398227, 398311, 398393, 398477, 398569, 398627, 398711, 398771]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block1 : covered 398771 400823 := by
  apply covers_of_check [398863, 398941, 399031, 399107, 399197, 399283, 399353, 399439, 399527, 399617, 399691, 399781, 399871, 399953, 400033, 400123, 400217, 400307, 400391, 400481, 400559, 400651, 400739, 400823]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block2 : covered 400823 402769 := by
  apply covers_of_check [400903, 400997, 401087, 401179, 401243, 401329, 401417, 401507, 401593, 401671, 401743, 401827, 401917, 401993, 402071, 402139, 402223, 402313, 402403, 402487, 402581, 402631, 402697, 402769]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block3 : covered 402769 404713 := by
  apply covers_of_check [402863, 402949, 403043, 403133, 403219, 403309, 403391, 403483, 403577, 403661, 403729, 403817, 403901, 403993, 404081, 404167, 404251, 404323, 404399, 404489, 404557, 404597, 404671, 404713]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block4 : covered 404713 406739 := by
  apply covers_of_check [404783, 404851, 404941, 405029, 405091, 405179, 405269, 405347, 405439, 405529, 405611, 405703, 405799, 405893, 405989, 406073, 406169, 406253, 406349, 406423, 406517, 406591, 406673, 406739]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block5 : covered 406739 408869 := by
  apply covers_of_check [406817, 406907, 406993, 407083, 407179, 407273, 407369, 407437, 407527, 407621, 407717, 407807, 407899, 407993, 408077, 408173, 408263, 408347, 408437, 408533, 408623, 408719, 408809, 408869]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block6 : covered 408869 410929 := by
  apply covers_of_check [408959, 409043, 409121, 409217, 409291, 409379, 409471, 409543, 409639, 409733, 409823, 409909, 409999, 410093, 410173, 410257, 410353, 410413, 410507, 410587, 410671, 410759, 410833, 410929]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block7 : covered 410929 412987 := by
  apply covers_of_check [411013, 411101, 411197, 411287, 411379, 411473, 411569, 411641, 411737, 411833, 411923, 412019, 412109, 412201, 412289, 412343, 412411, 412493, 412589, 412667, 412739, 412831, 412903, 412987]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block8 : covered 412987 415111 := by
  apply covers_of_check [413081, 413167, 413263, 413353, 413443, 413537, 413629, 413719, 413807, 413887, 413981, 414077, 414157, 414241, 414331, 414413, 414503, 414577, 414653, 414737, 414833, 414929, 415013, 415111]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block9 : covered 415111 417133 := by
  apply covers_of_check [415201, 415273, 415343, 415427, 415523, 415609, 415697, 415787, 415879, 415969, 416023, 416107, 416201, 416291, 416389, 416477, 416573, 416659, 416719, 416797, 416887, 416963, 417037, 417133]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block10 : covered 417133 419281 := by
  apply covers_of_check [417227, 417317, 417383, 417479, 417577, 417671, 417763, 417839, 417931, 418027, 418109, 418207, 418303, 418391, 418471, 418559, 418657, 418751, 418849, 418939, 418997, 419087, 419183, 419281]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block11 : covered 419281 421303 := by
  apply covers_of_check [419351, 419449, 419537, 419623, 419711, 419803, 419893, 419959, 420047, 420103, 420193, 420271, 420367, 420457, 420551, 420613, 420691, 420781, 420859, 420941, 421037, 421133, 421207, 421303]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block12 : covered 421303 423503 := by
  apply covers_of_check [421397, 421493, 421559, 421657, 421741, 421831, 421913, 421997, 422089, 422183, 422267, 422363, 422459, 422557, 422657, 422753, 422827, 422927, 423019, 423109, 423209, 423307, 423403, 423503]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block13 : covered 423503 425653 := by
  apply covers_of_check [423601, 423697, 423791, 423887, 423977, 424037, 424129, 424223, 424313, 424397, 424493, 424577, 424667, 424757, 424849, 424939, 425039, 425123, 425207, 425297, 425393, 425489, 425563, 425653]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block14 : covered 425653 427813 := by
  apply covers_of_check [425713, 425813, 425911, 426011, 426103, 426197, 426287, 426383, 426469, 426563, 426661, 426761, 426859, 426941, 427039, 427117, 427213, 427309, 427403, 427477, 427541, 427621, 427717, 427813]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block15 : covered 427813 429917 := by
  apply covers_of_check [427913, 428003, 428093, 428177, 428273, 428369, 428429, 428509, 428579, 428677, 428777, 428873, 428957, 429043, 429139, 429227, 429283, 429367, 429467, 429563, 429661, 429733, 429827, 429917]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block16 : covered 429917 432143 := by
  apply covers_of_check [430013, 430093, 430193, 430289, 430357, 430453, 430553, 430649, 430747, 430847, 430921, 431021, 431107, 431203, 431297, 431399, 431479, 431581, 431671, 431759, 431857, 431947, 432043, 432143]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block17 : covered 432143 434461 := by
  apply covers_of_check [432241, 432343, 432437, 432539, 432637, 432737, 432833, 432931, 433033, 433123, 433207, 433309, 433399, 433501, 433577, 433679, 433781, 433883, 433981, 434081, 434179, 434267, 434363, 434461]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block18 : covered 434461 436757 := by
  apply covers_of_check [434563, 434659, 434761, 434857, 434957, 435059, 435161, 435263, 435359, 435451, 435553, 435653, 435751, 435847, 435949, 436027, 436127, 436217, 436313, 436399, 436483, 436571, 436673, 436757]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block19 : covered 436757 439009 := by
  apply covers_of_check [436853, 436913, 437011, 437113, 437201, 437293, 437389, 437473, 437557, 437653, 437753, 437849, 437947, 438049, 438143, 438241, 438341, 438443, 438533, 438631, 438733, 438833, 438913, 439009]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block20 : covered 439009 440000 := by
  apply covers_of_check [439081, 439183, 439279, 439381, 439471, 439573, 439667, 439771, 439867, 439969, 440047]
  decide +kernel

private theorem prime_chain : covered 396833 440000 := by
  exact cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (cover_trans (block0) block1) block2) block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15) block16) block17) block18) block19) block20

private theorem exp_nat_lower (n : ℕ) (hn : n ≠ 0) : (2.718 : ℝ) ^ n < Real.exp n := by
  calc
    _ < Real.exp 1 ^ n :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) hn
    _ = _ := by rw [← Real.exp_nat_mul]; simp

private theorem log_small {x : ℝ} (hx : 0 < x) (h : x < 396833) :
    Real.log x < 129 / 10 := by
  apply (Real.log_lt_iff_lt_exp hx).2
  have ht := Real.sum_le_exp_of_nonneg (x := (9 / 10 : ℝ)) (by norm_num) 5
  have h9 : (2453 / 1000 : ℝ) ≤ Real.exp (9 / 10) := by
    refine le_trans ?_ ht
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h12 := exp_nat_lower 12 (by decide)
  simp only [Nat.cast_ofNat] at h12
  calc
    x < 397000 := by linarith
    _ < (2.718 : ℝ) ^ 12 * (2453 / 1000 : ℝ) := by norm_num
    _ ≤ Real.exp 12 * Real.exp (9 / 10) :=
      mul_le_mul h12.le h9 (by norm_num) (by positivity)
    _ = Real.exp (129 / 10) := by rw [← Real.exp_add]; norm_num

private theorem log_large {x : ℝ} (hx : 0 < x) (h : x < 440000) :
    Real.log x < 13 := by
  apply (Real.log_lt_iff_lt_exp hx).2
  have hp := exp_nat_lower 13 (by decide)
  simp only [Nat.cast_ofNat] at hp
  exact h.trans ((by norm_num : (440000 : ℝ) < (2.718 : ℝ) ^ 13).trans hp)

private theorem enlarge {x p L : ℝ} (hx : 1 < x) (hl : Real.log x ≤ L)
    (hp : p ≤ x + x / (25 * L ^ 2)) : p ≤ x * (1 + 1 / (25 * Real.log x ^ 2)) := by
  have hx' : 0 ≤ x := by linarith
  have hlog := Real.log_pos hx
  have hpos : 0 < 25 * Real.log x ^ 2 := by positivity
  have hle : 25 * Real.log x ^ 2 ≤ 25 * L ^ 2 := by gcongr
  calc
    p ≤ x + x / (25 * L ^ 2) := hp
    _ ≤ x + x / (25 * Real.log x ^ 2) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hx' hpos hle)
    _ = _ := by ring

theorem OMA.solution : OMA.R_oeis_a088104_R1_H2_R1_H1_R1.H1 := by
  intro x hx hu
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  by_cases hs : x < 396833
  · refine ⟨396833, prime_of_gcd (by decide) (by decide) (by decide +kernel), hs, ?_⟩
    refine enlarge hx1 (log_small hx0 hs).le ?_
    have hnum : (396833 : ℝ) ≤ 396738 + 396738 / (25 * (129 / 10 : ℝ) ^ 2) := by
      norm_num
    exact hnum.trans (add_le_add hx (div_le_div_of_nonneg_right hx (by positivity)))
  · obtain ⟨p, hp, hxp, hpx⟩ := prime_chain x (le_of_not_gt hs) hu
    refine ⟨p, hp, hxp, enlarge hx1 (log_large hx0 hu).le ?_⟩
    norm_num at hpx ⊢
    exact hpx
