import OMAStatements.S_oeis_a308669
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.MonotoneConvergence

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_oeis_a308669_proof

open OMA.S_oeis_a308669 Filter
open scoped Topology BigOperators

/-! ### Part 1: Basic properties of `next`, `step`, `state` -/

private lemma coprime_of_bezout {x s u v : ℕ} (h : u * x = v * s + 1) : x.Coprime s := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : x.gcd s ∣ u * x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x s) u
  have h2 : x.gcd s ∣ v * s := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x s) v
  rw [h] at h1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

private lemma not_coprime_of_dvd {z s d : ℕ} (hd : 1 < d) (hz : z % d = 0) (hs : s % d = 0) :
    ¬ z.Coprime s := by
  intro h
  have h1 : d ∣ z := Nat.dvd_of_mod_eq_zero hz
  have h2 : d ∣ s := Nat.dvd_of_mod_eq_zero hs
  have h3 : d ∣ 1 := by
    have := Nat.dvd_gcd h1 h2
    rwa [h.gcd_eq_one] at this
  have := Nat.le_of_dvd one_pos h3
  omega

private lemma next_set_nonempty (p s : ℕ) (hs : 0 < s) :
    {x : ℕ | p < x ∧ x.Coprime s}.Nonempty := by
  refine ⟨(p + 1) * s + 1, ?_, ?_⟩
  · nlinarith
  · exact coprime_of_bezout (u := 1) (v := p + 1) (by ring)

private lemma lt_next (p s : ℕ) (hs : 0 < s) : p < next p s :=
  (Nat.sInf_mem (next_set_nonempty p s hs)).1

private lemma next_coprime (p s : ℕ) (hs : 0 < s) : (next p s).Coprime s :=
  (Nat.sInf_mem (next_set_nonempty p s hs)).2

private lemma state_invariants (k : ℕ) :
    0 < (state 3 k).1 ∧ 0 < (state 3 k).2 ∧ (state 3 k).2 ≤ 2 * (state 3 k).1 := by
  induction k with
  | zero =>
    simp [state]
  | succ k ih =>
    rcases ih with ⟨ha, hs, hle⟩
    simp only [state, step]
    set a := (state 3 k).1
    set s := (state 3 k).2
    have hx : a < next a s := lt_next a s hs
    have hy : next a s < next (next a s) s := lt_next (next a s) s hs
    refine ⟨by omega, by omega, by omega⟩

private lemma state_fst_step_gt (k : ℕ) :
    2 * (state 3 k).1 < (state 3 (k + 1)).1 := by
  have hs : 0 < (state 3 k).2 := (state_invariants k).2.1
  simp only [state, step]
  have hx : (state 3 k).1 < next (state 3 k).1 (state 3 k).2 := lt_next _ _ hs
  have hy : next (state 3 k).1 (state 3 k).2 < next (next (state 3 k).1 (state 3 k).2) (state 3 k).2 :=
    lt_next _ _ hs
  omega

/-! ### Part 2: Verified exact computation of `state 3 108` -/

private def checkDivs (z s : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (1 < d) && (z % d == 0) && (s % d == 0) && checkDivs (z + 1) s ds

private lemma checkDivs_sound (z s : ℕ) (ds : List ℕ) (h : checkDivs z s ds = true) :
    ∀ m, z ≤ m → m < z + ds.length → ¬ m.Coprime s := by
  induction ds generalizing z with
  | nil =>
    intro m h1 h2
    simp at h2
    omega
  | cons d ds ih =>
    simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hd, hzd⟩, hsd⟩, hrest⟩ := h
    intro m hm1 hm2
    simp only [List.length_cons] at hm2
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact not_coprime_of_dvd hd hzd hsd
    · exact ih (z + 1) hrest m (by omega) (by omega)

private def checkNext (p s u : ℕ) (ds : List ℕ) : Bool :=
  let x := p + 1 + ds.length
  (1 < s) && ((u * x) % s == 1) && checkDivs (p + 1) s ds

private lemma checkNext_sound (p s u : ℕ) (ds : List ℕ) (h : checkNext p s u ds = true) :
    next p s = p + 1 + ds.length := by
  simp only [checkNext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hs, hmod⟩, hdivs⟩ := h
  set x := p + 1 + ds.length
  have hpx : p < x := by omega
  have hcop : x.Coprime s := by
    have hdiv := Nat.div_add_mod (u * x) s
    have hbez : u * x = (u * x / s) * s + 1 := by
      rw [hmod] at hdiv
      linarith
    exact coprime_of_bezout hbez
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpx, hcop⟩
  · apply le_csInf (⟨x, hpx, hcop⟩ : {m : ℕ | p < m ∧ m.Coprime s}.Nonempty)
    intro m ⟨hm1, hm2⟩
    by_contra hlt
    push Not at hlt
    exact checkDivs_sound (p + 1) s ds hdivs m (by omega) (by omega) hm2

private noncomputable def iterStep : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterStep n (step st)

private lemma iterStep_step (n : ℕ) (st : ℕ × ℕ) :
    iterStep n (step st) = step (iterStep n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => exact ih (step st)

private lemma state_eq_iterStep (n : ℕ) : state 3 n = iterStep n (3, 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state, ih, iterStep, iterStep_step]

private def checkChain (a s : ℕ) : List (ℕ × List ℕ × ℕ × List ℕ) → ℕ → ℕ → Bool
  | [], a', s' => (a == a') && (s == s')
  | (ux, dx, uy, dy) :: rest, a', s' =>
    let x := a + 1 + dx.length
    let y := x + 1 + dy.length
    checkNext a s ux dx && checkNext x s uy dy && checkChain (x + y) (s + (x + y)) rest a' s'

private lemma checkChain_sound (certs : List (ℕ × List ℕ × ℕ × List ℕ)) (a s a' s' : ℕ)
    (h : checkChain a s certs a' s' = true) :
    iterStep certs.length (a, s) = (a', s') := by
  induction certs generalizing a s with
  | nil =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    simp [iterStep, h.1, h.2]
  | cons c rest ih =>
    rcases c with ⟨ux, dx, uy, dy⟩
    simp only [checkChain, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hy⟩, hrest⟩ := h
    have hnx : next a s = a + 1 + dx.length := checkNext_sound a s ux dx hx
    have hny : next (a + 1 + dx.length) s = (a + 1 + dx.length) + 1 + dy.length :=
      checkNext_sound (a + 1 + dx.length) s uy dy hy
    simp only [List.length_cons, iterStep, step, hnx, hny]
    exact ih _ _ hrest

private def certs108 : List (ℕ × List ℕ × ℕ × List ℕ) :=
[
  (1, [2], 3, [2]),
  (5, [], 15, [2]),
  (41, [], 27, [2]),
  (29, [], 71, [2]),
  (197, [], 79, [2]),
  (277, [], 353, [2, 3, 2]),
  (31, [], 971, [2, 3, 2, 5, 2, 11, 2, 3, 2]),
  (1057, [], 1361, [2, 3, 2]),
  (1555, [], 635, [2, 3, 2]),
  (5443, [], 7337, [2, 3, 2]),
  (1867, [], 3071, [2, 3, 2]),
  (18031, [], 16133, [2, 3, 2]),
  (4483, [], 39647, [2, 3, 2]),
  (127795, [], 73931, [2, 3, 2]),
  (145171, [], 155423, [2, 3, 2]),
  (98185, [], 196601, [2, 3, 2]),
  (357883, [], 110291, [2, 3, 2]),
  (1573843, [], 1233671, [2, 3, 2]),
  (1971163, [], 2486063, [2, 3, 2]),
  (1539367, [], 1440053, [2, 3, 2]),
  (10454791, [], 13833613, [2, 3, 2, 5, 2]),
  (18576357, [], 32236247, [2]),
  (27921213, [], 44857875, [2]),
  (12455519, [3, 2], 27024145, [2]),
  (150962545, [], 49943383, [2, 3, 2, 11, 2]),
  (314511441, [], 526988947, [2]),
  (737095757, [], 933892755, [2]),
  (1586735471, [3, 2], 729882889, [2]),
  (1869524665, [], 2910611357, [2, 3, 2]),
  (445263511, [], 4401010355, [2, 3, 2]),
  (5071328539, [], 4491172583, [2, 3, 2]),
  (18711594079, [], 24345110987, [2, 3, 2]),
  (12567346063, [], 47933670995, [2, 3, 2]),
  (131655517543, [], 107837496563, [2, 3, 2]),
  (179896068691, [], 201815806103, [2, 3, 2]),
  (223434541351, [], 336896274221, [2, 3, 2]),
  (679974131587, [], 300828265415, [2, 3, 2]),
  (129366721879, [], 9608138495, [2, 3, 2]),
  (717184876915, [], 355904827631, [2, 3, 2]),
  (4118145869155, [], 328881855395, [2, 3, 2]),
  (10390129800883, [], 1925932145219, [2, 3, 2]),
  (3020054887237, [], 139318008191, [2, 3, 2]),
  (40158690109243, [], 41110510875191, [2, 3, 2]),
  (66392532642265, [], 89962004573243, [2, 3, 2]),
  (34363752794303, [7, 2, 3, 2], 241190543102809, [2]),
  (322271619294973, [], 377105594873201, [2, 3, 2]),
  (839895291301747, [], 816884461403069, [2, 3, 2]),
  (23612961167767, [], 1646832358848179, [2, 3, 2]),
  (3655222569956599, [], 2658011615661311, [2, 3, 2]),
  (272096373721315, [], 6744674198501327, [2, 3, 2]),
  (13233221528705357, [11, 2, 3, 2], 5511610692086729, [2, 5, 2, 3, 2]),
  (19726053979659623, [], 13472826136212123, [2]),
  (38061438129703481, [41, 2], 27815702163211853, [2, 7, 2, 5, 2]),
  (99252220776716291, [], 41192719234069557, [2]),
  (56905405952219867, [], 245994582121124757, [2]),
  (78919763547391607, [], 451387841948683767, [2, 11, 2]),
  (373054547630439775, [], 460291805270820461, [2]),
  (71818579545801785, [], 1117029609640805563, [2]),
  (3912832043019238285, [], 3196509102595307801, [2, 3, 2]),
  (8155382929095306805, [], 4301752326489060221, [2, 3, 2]),
  (9849445096834647307, [], 3181757917240947671, [2, 3, 2]),
  (1673063636806697521, [], 34024371777024015383, [2, 3, 2]),
  (41660865323714473687, [], 74605949095464977327, [2, 3, 2]),
  (62965840352809084861, [], 6357641819865450629, [2, 3, 2]),
  (62392464800334898363, [], 152539189418968215815, [2, 3, 2]),
  (522829950474666063253, [], 425537190912753178301, [2, 3, 2]),
  (323993454005194844863, [], 1182417594868305596807, [2, 3, 2]),
  (1902353201593480015403, [13, 2, 3, 2], 844423454469209937229, [2]),
  (4641532895426783099089, [], 647772679757472791081, [2, 3, 2]),
  (8537060048491595640835, [], 1234638134621728185035, [2, 3, 2]),
  (12750641647713040696555, [], 6539288729004463521545, [2, 3, 2]),
  (7298458770787243790947, [], 8350768296588234318359, [2, 3, 2]),
  (30670243765256170862647, [], 18148709702457855225329, [2, 3, 2]),
  (25084350976915828904119, [], 29913178255104375309467, [2, 3, 2]),
  (82533281231519034756493, [], 42189894270213798106031, [2, 3, 2]),
  (520166180564374741061779, [], 475568507592254819050463, [2, 3, 2]),
  (445385650488503929948291, [], 701344632735515933831057, [2, 3, 2]),
  (727136700584066522047495, [], 2215821194932401715237811, [2, 3, 2]),
  (1094872978771227987370603, [], 3488591277283345997640011, [2, 3, 2]),
  (8593063176699311319071779, [], 4589350239609796615068791, [2, 3, 2]),
  (5372391036237006849442537, [], 11000139701473841543272049, [2, 3, 2]),
  (33645153895034224496637071, [11, 2, 3, 2], 15065042643113101528042705, [2]),
  (20440007606233856344580689, [], 32057508056699965935726677, [2, 3, 2]),
  (73340157345409632702593833, [], 35995429646865227284096693, [2, 3, 2, 19, 2]),
  (247081043212041695836285389, [], 5267623850760764968404403, [2]),
  (172075712458184988967877311, [], 544936771234421457126491181, [2]),
  (149937920719366872139877153, [3, 2], 80146491030228670565504239, [2]),
  (343484961558122873852161099, [], 2144103968670968442775000817, [2, 3, 2]),
  (1060066512407249394941283439, [], 3063478401628043077615545239, [2, 3, 2]),
  (1572999863390870310189446375, [7, 2, 3, 2], 2158718913646966357960938979, [2]),
  (10635639525772858641661211857, [], 13396766291016177764610745997, [2, 3, 2]),
  (25079932816653409693536457687, [], 31178899773343292784090235727, [2, 3, 2]),
  (73297871424104300629212525343, [], 33779610792453320636306375771, [2, 3, 2]),
  (114613844626298087384492691811, [], 134568539363545355658935147135, [2, 3, 2]),
  (265728203753059387823234782387, [], 287738065047490888237216831313, [2, 3, 2]),
  (203846783894343186486193787551, [], 576567576029822668654974262993, [2, 3, 2, 5, 2]),
  (655130075946557721402766686309, [], 1010824461787311611471334189319, [2]),
  (1000360440443757661042024311821, [], 328522860382153993219485391323, [2]),
  (2520382349848679481539370809471, [3, 2], 2849129021616508077403072116961, [2]),
  (3727678892835431317409206746913, [], 1410642503798018735729653120877, [2, 3, 2]),
  (16167999114715121038518195805897, [], 2987582733798088387072263193811, [2, 3, 2]),
  (28809372989684063969178988589971, [], 16358654018279888741490923470343, [2, 3, 2]),
  (4724902099535078675340358807927, [], 29389032077575759633235430270563, [2, 3, 2]),
  (135883862226862136227493189674363, [], 139731032302984488853021260940211, [2, 3, 2]),
  (46635437795872599212835327904753, [], 166954746476375619464631616960739, [2, 3, 2]),
  (132178432148078242410468657669427, [], 370197508976820550682867296253951, [2, 3, 2]),
  (679578409758668897936313914842549, [], 570319032122483969555300165803289, [2, 3, 2]),
  (1159640804906729236442376772452043, [], 1323538812168347592934336260992171, [2, 3, 2])
]

private lemma state_108 :
    state 3 108 = (2631642769384294630849030116609018, 5263285538768589261698060233217358) := by
  have h : checkChain 3 4 certs108 2631642769384294630849030116609018
      5263285538768589261698060233217358 = true := by decide
  have hlen : certs108.length = 108 := by decide
  rw [state_eq_iterStep, ← hlen]
  exact checkChain_sound certs108 3 4 _ _ h

/-! ### Part 3: Elementary inclusion-exclusion gap bound -/

private lemma coprime_iff_forall_primeFactors_not_dvd {m s : ℕ} (hs : 0 < s) :
    m.Coprime s ↔ ∀ q ∈ s.primeFactors, ¬ q ∣ m := by
  constructor
  · intro h q hq hqm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqs : q ∣ s := Nat.dvd_of_mem_primeFactors hq
    have h1 : q ∣ 1 := by
      have := Nat.dvd_gcd hqm hqs
      rwa [h.gcd_eq_one] at this
    exact hqp.not_dvd_one h1
  · intro h
    by_contra hnc
    rw [Nat.coprime_iff_gcd_eq_one] at hnc
    set g := m.gcd s
    have hg0 : g ≠ 0 := by
      intro hg
      have : s = 0 := (Nat.gcd_eq_zero_iff.mp hg).2
      omega
    have hgp : g.minFac.Prime := Nat.minFac_prime hnc
    have hgm : g.minFac ∣ m := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left m s)
    have hgs : g.minFac ∣ s := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right m s)
    have hmem : g.minFac ∈ s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hgp, hgs, by omega⟩
    exact h g.minFac hmem hgm

private lemma prod_dvd_iff_forall_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (m : ℕ) :
    (∏ q ∈ S, q) ∣ m ↔ ∀ q ∈ S, q ∣ m := by
  constructor
  · intro h q hq
    exact dvd_trans (Finset.dvd_prod_of_mem id hq) h
  · intro h
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : a.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes (hS a (Finset.mem_insert_self a s))
          (hS q (Finset.mem_insert_of_mem hq))).mpr (fun hEq => ha (hEq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
          (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private lemma card_filter_dvd_Ioc (p L d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card = (p + L) / d - p / d := by
  have hbij : ((Finset.Ioc (p / d) ((p + L) / d)).card) =
      ((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card := by
    apply Finset.card_nbij' (fun k => d * k) (fun m => m / d)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 := Nat.div_add_mod p d
        have h2 := Nat.mod_lt p hd
        have h3 : d * (p / d + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        nlinarith
      · have h1 := Nat.mul_le_mul_left d hk.2
        have h2 := Nat.mul_div_le (p + L) d
        omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      rcases hm with ⟨⟨h1, h2⟩, hdm⟩
      have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hdm
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_left d hle
        have := Nat.mul_div_le p d
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter] at hm
      exact Nat.mul_div_cancel' hm.2
  rw [← hbij, Nat.card_Ioc]

private lemma abs_card_dvd_sub_div_le_one (p L d : ℕ) (hd : 0 < d) :
    |((((Finset.Ioc p (p + L)).filter (fun m => d ∣ m)).card : ℝ) - (L : ℝ) / (d : ℝ))| ≤ 1 := by
  rw [card_filter_dvd_Ioc p L d hd]
  have hle : p / d ≤ (p + L) / d := Nat.div_le_div_right (Nat.le_add_right p L)
  rw [Nat.cast_sub hle]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) * (((p + L) / d : ℕ) : ℝ) + (((p + L) % d : ℕ) : ℝ) = (p : ℝ) + (L : ℝ) := by
    exact_mod_cast Nat.div_add_mod (p + L) d
  have h2 : (d : ℝ) * ((p / d : ℕ) : ℝ) + ((p % d : ℕ) : ℝ) = (p : ℝ) := by
    exact_mod_cast Nat.div_add_mod p d
  have hm1 : (0 : ℝ) ≤ (((p + L) % d : ℕ) : ℝ) := by positivity
  have hm1' : (((p + L) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (p + L) hd
  have hm2 : (0 : ℝ) ≤ ((p % d : ℕ) : ℝ) := by positivity
  have hm2' : ((p % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt p hd
  have hmul : (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) =
      ((p % d : ℕ) : ℝ) - (((p + L) % d : ℕ) : ℝ) := by
    have hne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have hmul' : (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ) - (L : ℝ) / (d : ℝ)) =
        (d : ℝ) * ((((p + L) / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ)) - (L : ℝ) := by
      field_simp
    linarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma coprime_card_lower_bound (p L s : ℕ) (hs : 0 < s) :
    (L : ℝ) * (∏ q ∈ s.primeFactors, (1 - 1 / (q : ℝ))) - (2 : ℝ) ^ s.primeFactors.card ≤
      (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) := by
  set P := s.primeFactors
  have hcard : (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) =
      ∑ m ∈ Finset.Ioc p (p + L), (if m.Coprime s then (1 : ℝ) else 0) := by
    simp [Finset.sum_boole]
  have hind : ∀ m : ℕ, (if m.Coprime s then (1 : ℝ) else 0) =
      ∑ S ∈ P.powerset, (if (∏ q ∈ S, q) ∣ m then (-1 : ℝ) ^ S.card else 0) := by
    intro m
    have h1 : (if m.Coprime s then (1 : ℝ) else 0) =
        ∏ q ∈ P, (1 + if q ∣ m then (-1 : ℝ) else 0) := by
      by_cases hm : m.Coprime s
      · rw [if_pos hm]
        symm
        apply Finset.prod_eq_one
        intro q hq
        have hnd : ¬ q ∣ m := (coprime_iff_forall_primeFactors_not_dvd hs).mp hm q hq
        simp [hnd]
      · rw [if_neg hm]
        have hex : ∃ q ∈ P, q ∣ m := by
          by_contra hall
          push Not at hall
          exact hm ((coprime_iff_forall_primeFactors_not_dvd hs).mpr hall)
        rcases hex with ⟨q, hq, hqm⟩
        symm
        apply Finset.prod_eq_zero hq
        simp [hqm]
    rw [h1, Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    have hSp : ∀ q ∈ S, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)
    by_cases hdvd : (∏ q ∈ S, q) ∣ m
    · rw [if_pos hdvd]
      have hall := (prod_dvd_iff_forall_dvd hSp m).mp hdvd
      calc
        ∏ q ∈ S, (if q ∣ m then (-1 : ℝ) else 0) = ∏ _q ∈ S, (-1 : ℝ) := by
          apply Finset.prod_congr rfl
          intro q hq
          rw [if_pos (hall q hq)]
        _ = (-1 : ℝ) ^ S.card := by simp
    · rw [if_neg hdvd]
      have hex : ∃ q ∈ S, ¬ q ∣ m := by
        by_contra hall
        push Not at hall
        exact hdvd ((prod_dvd_iff_forall_dvd hSp m).mpr hall)
      rcases hex with ⟨q, hq, hqm⟩
      apply Finset.prod_eq_zero hq
      rw [if_neg hqm]
  have hsum : (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        (((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) := by
    rw [hcard]
    simp_rw [hind]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain : ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) =
      (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by
    have h2 : ∏ q ∈ P, (1 - 1 / (q : ℝ)) =
        ∑ S ∈ P.powerset, ∏ q ∈ S, (-(1 / (q : ℝ))) := by
      have : (fun q : ℕ => (1 : ℝ) - 1 / (q : ℝ)) = (fun q : ℕ => 1 + (-(1 / (q : ℝ)))) := by
        funext q; ring
      rw [this, Finset.prod_one_add]
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    ring
  rw [hsum, ← hmain]
  have herr : |∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
      ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
        (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))| ≤ (2 : ℝ) ^ P.card := by
    calc
      |∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
          ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
            (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))|
          ≤ ∑ S ∈ P.powerset, |(-1 : ℝ) ^ S.card *
            ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
              (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ P.powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro S hS
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hdpos : 0 < ∏ q ∈ S, q := by
            apply Finset.prod_pos
            intro q hq
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)).pos
          exact abs_card_dvd_sub_div_le_one p L (∏ q ∈ S, q) hdpos
      _ = (2 : ℝ) ^ P.card := by
          simp [Finset.card_powerset]
  have hsplit : (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        (((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ)) -
      (∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * ((L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card *
        ((((Finset.Ioc p (p + L)).filter (fun m => (∏ q ∈ S, q) ∣ m)).card : ℝ) -
          (L : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hle := (abs_le.mp herr).1
  linarith

private lemma prod_bound_primeFactors (s : ℕ) (hs : 0 < s) :
    (∏ q ∈ s.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (70 : ℝ) ^ 3 * (s : ℝ) := by
  set P := s.primeFactors
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun q => q < 11), mul_pow]
  have hsmall : ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) ≤ 70 := by
    have hsub : P.filter (fun q => q < 11) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      have hp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      have hlt : q < 11 := hq.2
      interval_cases q <;> first | exact absurd hp (by decide) | simp
    have h1 : ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) ≤ (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      intro q hq
      fin_cases hq <;> norm_num
    have hsmall_nn0 : 0 ≤ ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro q hq
      have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    calc
      ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)
          ≤ (∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) *
            (∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) := by
            have hge1 : 1 ≤ ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11),
                (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
              calc
                (1 : ℝ) = ∏ _q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11), (1 : ℝ) := by
                  simp
                _ ≤ ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ) \ P.filter (fun q => q < 11),
                    (2 * (q : ℝ)) / ((q : ℝ) - 1) :=
                  Finset.prod_le_prod (fun _ _ => by norm_num)
                    (fun q hq => h1 q (Finset.mem_sdiff.mp hq).1)
            nlinarith
      _ = ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ), (2 * (q : ℝ)) / ((q : ℝ) - 1) :=
            Finset.prod_sdiff hsub
      _ = 70 := by norm_num
  have hsmall_nn : 0 ≤ ∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro q hq
    have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  have hsmall3 : (∏ q ∈ P.filter (fun q => q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (70 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hsmall_nn hsmall 3
  have hlarge : (∏ q ∈ P.filter (fun q => ¬ q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤ (s : ℝ) := by
    rw [← Finset.prod_pow]
    calc
      ∏ q ∈ P.filter (fun q => ¬ q < 11), ((2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3
          ≤ ∏ q ∈ P.filter (fun q => ¬ q < 11), (q : ℝ) := by
            apply Finset.prod_le_prod
            · intro q hq
              have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
              have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
              have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              positivity
            · intro q hq
              have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
              have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
              have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              have hden : (0 : ℝ) < ((q : ℝ) - 1) ^ 3 := by positivity
              rw [div_pow, div_le_iff₀ hden]
              have hpoly : (q : ℝ) * ((q : ℝ) - 1) ^ 3 - (2 * (q : ℝ)) ^ 3 =
                  (q : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) - 11) + (3 * (q : ℝ) - 1)) := by ring
              have hnn1 : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 11) := by positivity
              have hnn2 : 0 ≤ 3 * (q : ℝ) - 1 := by linarith
              have hnn3 : 0 ≤ (q : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) - 11) + (3 * (q : ℝ) - 1)) := by
                nlinarith
              linarith
      _ = ((∏ q ∈ P.filter (fun q => ¬ q < 11), q : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ ((∏ q ∈ P, q : ℕ) : ℝ) := by
            exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ P)
              (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
      _ ≤ (s : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s)
  have hlarge_nn : 0 ≤ (∏ q ∈ P.filter (fun q => ¬ q < 11), (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 := by
    apply pow_nonneg
    apply Finset.prod_nonneg
    intro q hq
    have hge : 11 ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
    have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  exact mul_le_mul hsmall3 hlarge hlarge_nn (by positivity)

private lemma next_two_le_add_L {p s L : ℕ} (hs : 0 < s)
    (hL : 3 * (∏ q ∈ s.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ≤ (L : ℝ)) :
    next p s ≤ p + L ∧ next (next p s) s ≤ p + L := by
  set P := s.primeFactors
  have hprod_pos : 0 < ∏ q ∈ P, (1 - 1 / (q : ℝ)) := by
    apply Finset.prod_pos
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have : 1 / (q : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hprod_inv : (∏ q ∈ P, (2 * (q : ℝ)) / ((q : ℝ) - 1)) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) =
      (2 : ℝ) ^ P.card := by
    rw [← Finset.prod_mul_distrib]
    calc
      ∏ q ∈ P, ((2 * (q : ℝ)) / ((q : ℝ) - 1) * (1 - 1 / (q : ℝ))) = ∏ _q ∈ P, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      _ = (2 : ℝ) ^ P.card := by simp
  have hmul : 3 * (2 : ℝ) ^ P.card ≤ (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by
    calc
      3 * (2 : ℝ) ^ P.card = 3 * (∏ q ∈ P, (2 * (q : ℝ)) / ((q : ℝ) - 1)) *
          (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by rw [← hprod_inv]; ring
      _ ≤ (L : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hL (le_of_lt hprod_pos)
  have hcardR : (2 : ℝ) ≤ (((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card : ℝ) := by
    have hlb := coprime_card_lower_bound p L s hs
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ P.card := one_le_pow₀ (by norm_num)
    linarith
  have hcard : 2 ≤ ((Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)).card := by
    exact_mod_cast hcardR
  set F := (Finset.Ioc p (p + L)).filter (fun m => m.Coprime s)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set m₁ := F.min' hFne
  have hm₁ : m₁ ∈ F := Finset.min'_mem F hFne
  have hF2ne : (F.erase m₁).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hm₁]
    omega
  set m₂ := (F.erase m₁).min' hF2ne
  have hm₂' : m₂ ∈ F.erase m₁ := Finset.min'_mem (F.erase m₁) hF2ne
  have hm₂ : m₂ ∈ F := Finset.mem_of_mem_erase hm₂'
  have hne : m₂ ≠ m₁ := Finset.ne_of_mem_erase hm₂'
  simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hm₁ hm₂
  have hxm₁ : next p s ≤ m₁ := Nat.sInf_le ⟨hm₁.1.1, hm₁.2⟩
  have hm₁x : m₁ ≤ next p s := by
    apply Finset.min'_le F (next p s)
    simp only [F, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨lt_next p s hs, le_trans hxm₁ hm₁.1.2⟩, next_coprime p s hs⟩
  have hx_eq : next p s = m₁ := le_antisymm hxm₁ hm₁x
  have hm₁_lt_m₂ : m₁ < m₂ := lt_of_le_of_ne (Finset.min'_le F m₂ (Finset.mem_of_mem_erase hm₂')) hne.symm
  have hym₂ : next (next p s) s ≤ m₂ := by
    rw [hx_eq]
    exact Nat.sInf_le ⟨hm₁_lt_m₂, hm₂.2⟩
  exact ⟨le_trans hxm₁ hm₁.1.2, le_trans hym₂ hm₂.1.2⟩

/-! ### Part 4: Telescoping tail bound and convergence -/

private noncomputable def r (k : ℕ) : ℝ :=
  ((state 3 k).1 : ℝ) / (2 : ℝ) ^ (k + 3)

private lemma r_monotone : Monotone r := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [r]
  have hlt : (2 : ℝ) * ((state 3 k).1 : ℝ) < ((state 3 (k + 1)).1 : ℝ) := by
    exact_mod_cast state_fst_step_gt k
  have hpow : (2 : ℝ) ^ (k + 1 + 3) = 2 * (2 : ℝ) ^ (k + 3) := by
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  nlinarith

private noncomputable def tailBound (k : ℕ) : ℝ :=
  match k % 3 with
  | 0 => (280 : ℝ) / (4 : ℝ) ^ (k / 3)
  | 1 => (175 : ℝ) / (4 : ℝ) ^ (k / 3)
  | _ => (245 : ℝ) / (2 * (4 : ℝ) ^ (k / 3))

private lemma tailBound_nonneg (k : ℕ) : 0 ≤ tailBound k := by
  unfold tailBound
  split <;> positivity

private lemma tailBound_step (k : ℕ) :
    (420 : ℝ) * (2 : ℝ) ^ ((k + 7) / 3) / (2 : ℝ) ^ (k + 4) =
      tailBound k - tailBound (k + 1) := by
  set j := k / 3
  have hk : k = 3 * j + k % 3 := (Nat.div_add_mod k 3).symm
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hkm : k = 3 * j := by omega
    have h1m : (k + 1) % 3 = 1 := by omega
    have h1d : (k + 1) / 3 = j := by omega
    have h7d : (k + 7) / 3 = j + 2 := by omega
    simp only [tailBound, h0, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 16 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 4 = j + 2 * j + 4 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow1, hpow2]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  · have hkm : k = 3 * j + 1 := by omega
    have h1m : (k + 1) % 3 = 2 := by omega
    have h1d : (k + 1) / 3 = j := by omega
    have h7d : (k + 7) / 3 = j + 2 := by omega
    simp only [tailBound, h1, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 32 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 1 + 4 = j + 2 * j + 5 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow1, hpow2]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  · have hkm : k = 3 * j + 2 := by omega
    have h1m : (k + 1) % 3 = 0 := by omega
    have h1d : (k + 1) / 3 = j + 1 := by omega
    have h7d : (k + 7) / 3 = j + 3 := by omega
    simp only [tailBound, h2, h1m, h1d, h7d]
    have hpow1 : (2 : ℝ) ^ (k + 4) = 64 * (2 : ℝ) ^ j * (4 : ℝ) ^ j := by
      rw [hkm, show 3 * j + 2 + 4 = j + 2 * j + 6 by omega, pow_add, pow_add, pow_mul]
      norm_num
      ring
    have hpow2 : (2 : ℝ) ^ (j + 3) = 8 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    have hpow3 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hpow1, hpow2, hpow3]
    have hpos1 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hpos2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring

private lemma r_step_bound (k : ℕ) (hr : r k < 2) :
    r (k + 1) - r k ≤ tailBound k - tailBound (k + 1) := by
  have ha_lt : (state 3 k).1 < 2 ^ (k + 4) := by
    have hR : ((state 3 k).1 : ℝ) < (2 : ℝ) ^ (k + 4) := by
      simp only [r] at hr
      have hpow : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ, mul_comm]
      rw [div_lt_iff₀ (by positivity)] at hr
      linarith
    exact_mod_cast hR
  have hs_le : (state 3 k).2 ≤ 2 * (state 3 k).1 := (state_invariants k).2.2
  have hs_lt : (state 3 k).2 < 2 ^ (k + 5) := by
    have : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by
      rw [show k + 5 = (k + 4) + 1 by omega, pow_succ, mul_comm]
    omega
  have hs_pos : 0 < (state 3 k).2 := (state_invariants k).2.1
  set L := 210 * 2 ^ ((k + 7) / 3)
  have hL : 3 * (∏ q ∈ (state 3 k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ≤ (L : ℝ) := by
    have h3 := prod_bound_primeFactors (state 3 k).2 hs_pos
    have hpow3 : ((state 3 k).2 : ℝ) ≤ ((2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by
      have hsR : ((state 3 k).2 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := by exact_mod_cast le_of_lt hs_lt
      have hexp : k + 5 ≤ 3 * ((k + 7) / 3) := by omega
      calc
        ((state 3 k).2 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := hsR
        _ ≤ (2 : ℝ) ^ (3 * ((k + 7) / 3)) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        _ = ((2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by rw [mul_comm, pow_mul]
    have hcube : (∏ q ∈ (state 3 k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1)) ^ 3 ≤
        (70 * (2 : ℝ) ^ ((k + 7) / 3)) ^ 3 := by
      rw [mul_pow]
      exact le_trans h3 (mul_le_mul_of_nonneg_left hpow3 (by positivity))
    have hnn : 0 ≤ ∏ q ∈ (state 3 k).2.primeFactors, (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    have hle := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
    have hLR : (L : ℝ) = 3 * (70 * (2 : ℝ) ^ ((k + 7) / 3)) := by
      simp only [L]
      push_cast
      ring
    linarith
  have hxy := next_two_le_add_L (p := (state 3 k).1) hs_pos hL
  have hstep : (state 3 (k + 1)).1 ≤ 2 * (state 3 k).1 + 2 * L := by
    simp only [state, step]
    omega
  rw [← tailBound_step k]
  simp only [r]
  have hstepR : ((state 3 (k + 1)).1 : ℝ) ≤ 2 * ((state 3 k).1 : ℝ) + 2 * (L : ℝ) := by
    exact_mod_cast hstep
  have h2L : 2 * (L : ℝ) = (420 : ℝ) * (2 : ℝ) ^ ((k + 7) / 3) := by
    simp only [L]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (k + 1 + 3) = (2 : ℝ) ^ (k + 4) := by congr 1
  have hpow' : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by
    rw [show k + 4 = (k + 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 4) := by positivity
  have hsub : ((state 3 (k + 1)).1 : ℝ) / (2 : ℝ) ^ (k + 4) -
      ((state 3 k).1 : ℝ) / (2 : ℝ) ^ (k + 3) =
      (((state 3 (k + 1)).1 : ℝ) - 2 * ((state 3 k).1 : ℝ)) / (2 : ℝ) ^ (k + 4) := by
    rw [hpow']
    have : (2 : ℝ) ^ (k + 3) ≠ 0 := by positivity
    field_simp
  rw [hsub]
  apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
  linarith

private lemma r_108_val :
    r 108 = (2631642769384294630849030116609018 : ℝ) / (2 : ℝ) ^ 111 := by
  simp only [r, state_108]
  norm_num

private lemma tailBound_108_val :
    tailBound 108 = (280 : ℝ) / (4 : ℝ) ^ 36 := by
  simp only [tailBound]

private lemma r_108_add_tail_lt_two : r 108 + tailBound 108 < 2 := by
  rw [r_108_val, tailBound_108_val]
  norm_num

private lemma r_tail_induction (m : ℕ) :
    r (108 + m) + tailBound (108 + m) ≤ r 108 + tailBound 108 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : r (108 + m) < 2 := by
      have htb := tailBound_nonneg (108 + m)
      have h2 := r_108_add_tail_lt_two
      linarith
    have hstep := r_step_bound (108 + m) hr
    rw [show 108 + (m + 1) = (108 + m) + 1 by omega]
    linarith

private lemma r_le_upper (k : ℕ) : r k ≤ r 108 + tailBound 108 := by
  by_cases hk : k ≤ 108
  · have h1 := r_monotone hk
    have h2 := tailBound_nonneg 108
    linarith
  · have hk' : 108 ≤ k := by omega
    have h1 := r_tail_induction (k - 108)
    rw [show 108 + (k - 108) = k by omega] at h1
    have h2 := tailBound_nonneg k
    linarith

private lemma term_shift (k : ℕ) :
    ((term 3 (k + 2) : ℝ) / (2 : ℝ) ^ ((k + 2) + 1)) = r k := by
  simp only [term, r]
  cases k with
  | zero =>
    simp [state]
  | succ k =>
    have h1 : k + 1 + 2 ≠ 1 := by omega
    simp [h1]

end OMA_oeis_a308669_proof

open OMA_oeis_a308669_proof OMA.S_oeis_a308669 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a308669.main := by
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨r 108 + tailBound 108, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact r_le_upper k
  refine ⟨⨆ k, r k, ?_, ?_, ?_⟩
  · have h1 : (1.0136719224974731811 : ℝ) ≤ r 108 := by
      rw [r_108_val]
      norm_num
    exact le_trans h1 (le_ciSup hbdd 108)
  · have h1 : (⨆ k, r k) ≤ r 108 + tailBound 108 := ciSup_le r_le_upper
    have h2 : r 108 + tailBound 108 < 1.0136719224974731811 + 1 / 10 ^ 19 := by
      rw [r_108_val, tailBound_108_val]
      norm_num
    exact lt_of_le_of_lt h1 h2
  · rw [← Filter.tendsto_add_atTop_iff_nat 2]
    have hfun : (fun k : ℕ => (term 3 (k + 2) : ℝ) / (2 : ℝ) ^ ((k + 2) + 1)) = r := by
      funext k
      exact term_shift k
    rw [hfun]
    exact tendsto_atTop_ciSup r_monotone hbdd
